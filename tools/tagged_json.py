"""BurntSushi `toml-test` tagged JSON conversion & exact TOML 1.0.0 equality comparison.

BurntSushi tagged JSON represents every TOML scalar as `{"type": <tag>, "value": <str>}`
where `<tag>` is one of:
  `string`, `integer`, `float`, `bool`, `datetime`, `datetime-local`, `date-local`, `time-local`.
Tables are JSON objects and arrays are JSON arrays.
"""

from __future__ import annotations

import datetime
import math
import re
from typing import Any

_OFFSET_DT_RE = re.compile(
    r"^(\d{4})-(\d{2})-(\d{2})[Tt ](\d{2}):(\d{2}):(\d{2})(?:\.(\d+))?"
    r"(?:([Zz])|([+-])(\d{2}):(\d{2}))$"
)
_LOCAL_DT_RE = re.compile(
    r"^(\d{4})-(\d{2})-(\d{2})[Tt ](\d{2}):(\d{2}):(\d{2})(?:\.(\d+))?$"
)
_LOCAL_TIME_RE = re.compile(r"^(\d{2}):(\d{2}):(\d{2})(?:\.(\d+))?$")


def is_tagged_leaf(obj: Any) -> bool:
    """Distinguish a BurntSushi tagged scalar leaf from a TOML table with keys 'type'/'value'."""
    return (
        isinstance(obj, dict)
        and set(obj.keys()) == {"type", "value"}
        and isinstance(obj["type"], str)
        and isinstance(obj["value"], str)
    )


def py_to_tagged(val: Any) -> Any:
    """Convert Python TOML values (from tomllib/tomli/rtoml/tomlkit) to BurntSushi tagged JSON."""
    if isinstance(val, bool):
        return {"type": "bool", "value": "true" if val else "false"}
    if isinstance(val, int):
        return {"type": "integer", "value": str(val)}
    if isinstance(val, float):
        if math.isnan(val):
            return {"type": "float", "value": "nan"}
        if math.isinf(val):
            return {"type": "float", "value": "inf" if val > 0 else "-inf"}
        return {"type": "float", "value": repr(val)}
    if isinstance(val, str):
        return {"type": "string", "value": val}
    if isinstance(val, datetime.datetime):
        if val.tzinfo is not None:
            return {"type": "datetime", "value": val.isoformat()}
        return {"type": "datetime-local", "value": val.isoformat()}
    if isinstance(val, datetime.date):
        return {"type": "date-local", "value": val.isoformat()}
    if isinstance(val, datetime.time):
        return {"type": "time-local", "value": val.isoformat()}
    if isinstance(val, list):
        return [py_to_tagged(x) for x in val]
    if isinstance(val, dict):
        return {str(k): py_to_tagged(v) for k, v in val.items()}
    return {"type": "string", "value": str(val)}


def _parse_offset_dt_ns(s: str, max_frac_digits: int) -> tuple[int, int]:
    """Return `(utc_whole_seconds_since_epoch, subsec_nanos)` for exact instant comparison."""
    m = _OFFSET_DT_RE.match(s.strip())
    if not m:
        raise ValueError(f"Invalid offset datetime: {s!r}")
    yr, mo, dy, hr, mi, sc, frac, z, sign, oh, om = m.groups()
    if z:
        tz = datetime.timezone.utc
    else:
        delta = datetime.timedelta(hours=int(oh), minutes=int(om))
        if sign == "-":
            delta = -delta
        tz = datetime.timezone(delta)
    dt = datetime.datetime(int(yr), int(mo), int(dy), int(hr), int(mi), int(sc), tzinfo=tz)
    epoch = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)
    whole_secs = int((dt - epoch).total_seconds())
    frac_str = (frac or "")[:max_frac_digits].ljust(9, "0")
    return whole_secs, int(frac_str)


def _norm_local_dt(s: str, max_frac_digits: int) -> str:
    m = _LOCAL_DT_RE.match(s.strip())
    if not m:
        return s.strip()
    yr, mo, dy, hr, mi, sc, frac = m.groups()
    f = (frac or "")[:max_frac_digits].rstrip("0")
    return f"{yr}-{mo}-{dy}T{hr}:{mi}:{sc}" + (f".{f}" if f else "")


def _norm_local_time(s: str, max_frac_digits: int) -> str:
    m = _LOCAL_TIME_RE.match(s.strip())
    if not m:
        return s.strip()
    hr, mi, sc, frac = m.groups()
    f = (frac or "")[:max_frac_digits].rstrip("0")
    return f"{hr}:{mi}:{sc}" + (f".{f}" if f else "")


def tagged_json_equal(
    a: Any, b: Any, *, max_frac_digits: int = 9, rel_tol: float = 1e-12
) -> bool:
    """Compare two BurntSushi `toml-test` tagged JSON trees for TOML 1.0.0 semantic equality."""
    if is_tagged_leaf(a) and is_tagged_leaf(b):
        t1, t2 = a["type"], b["type"]
        if t1 != t2:
            return False
        v1, v2 = a["value"], b["value"]
        if t1 == "integer":
            try:
                return int(v1) == int(v2)
            except ValueError:
                return bool(v1 == v2)
        if t1 == "float":
            try:
                f1, f2 = float(v1), float(v2)
            except ValueError:
                return bool(v1 == v2)
            if math.isnan(f1) and math.isnan(f2):
                return True
            if math.isinf(f1) or math.isinf(f2):
                return f1 == f2
            return f1 == f2 or math.isclose(f1, f2, rel_tol=rel_tol, abs_tol=0.0)
        if t1 == "datetime":
            try:
                return _parse_offset_dt_ns(v1, max_frac_digits) == _parse_offset_dt_ns(
                    v2, max_frac_digits
                )
            except ValueError:
                return bool(v1 == v2)
        if t1 == "datetime-local":
            return _norm_local_dt(v1, max_frac_digits) == _norm_local_dt(
                v2, max_frac_digits
            )
        if t1 == "time-local":
            return _norm_local_time(v1, max_frac_digits) == _norm_local_time(
                v2, max_frac_digits
            )
        return bool(v1 == v2)

    if is_tagged_leaf(a) or is_tagged_leaf(b):
        return False

    if isinstance(a, dict) and isinstance(b, dict):
        if a.keys() != b.keys():
            return False
        return all(
            tagged_json_equal(
                a[k], b[k], max_frac_digits=max_frac_digits, rel_tol=rel_tol
            )
            for k in a
        )
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(
            tagged_json_equal(x, y, max_frac_digits=max_frac_digits, rel_tol=rel_tol)
            for x, y in zip(a, b)
        )
    return bool(a == b)
