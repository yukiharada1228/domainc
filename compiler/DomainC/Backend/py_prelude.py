from dataclasses import dataclass
from enum import Enum
import re as _re
from typing import Any, Callable, Dict, Generic, Optional, Sequence, Tuple, TypeVar, Union

_T = TypeVar("_T")
_E = TypeVar("_E")
_A = TypeVar("_A")
_B = TypeVar("_B")


@dataclass(frozen=True)
class Ok(Generic[_T]):
    """A successful Result (Lean `Except.ok`)."""

    value: _T


@dataclass(frozen=True)
class Err(Generic[_E]):
    """A failed Result (Lean `Except.error`)."""

    error: _E


Result = Union[Ok[_T], Err[_E]]


@dataclass(frozen=True)
class Some(Generic[_T]):
    """A present Option value; an absent one is `None`."""

    value: _T


Option = Optional[Some[_T]]


@dataclass(frozen=True)
class Inl(Generic[_A]):
    value: _A


@dataclass(frozen=True)
class Inr(Generic[_B]):
    value: _B


Sum = Union[Inl[_A], Inr[_B]]


def _nat_sub(a: int, b: int) -> int:
    """Lean Nat subtraction: saturates at zero."""
    return a - b if a >= b else 0


def _nat_div(a: int, b: int) -> int:
    """Lean Nat division: truncating, x / 0 = 0."""
    return a // b if b else 0


def _nat_mod(a: int, b: int) -> int:
    """Lean Nat remainder: x % 0 = x."""
    return a % b if b else a


# Type descriptors drive the JSON codec and the façade conversion:
#   ("bool",) ("unit",) ("nat",) ("int",)
#   ("enum", constructors, enum class | None)
#   ("prod", a, b) ("sum", a, b) ("option", a) ("result", e, a) ("list", a)
#   ("rec", field names, field descriptors, dataclass | None, attribute names)
#   ("var", constructors, one "rec" descriptor per constructor)
# Internal values: Nat/Int are int, enums str, products 2-tuples, sums
# (0, x) | (1, x), options None | (x,), results (True, v) | (False, e),
# lists tuples, records right-nested 2-tuples, variants nested sums.
_DECIMAL = _re.compile(r"0|-?[1-9][0-9]*")


def _obj(j: Any, keys: Sequence[str]) -> Dict[str, Any]:
    if type(j) is not dict or len(j) != len(keys):
        raise ValueError("expected an object with keys " + ", ".join(keys))
    for k in keys:
        if k not in j:
            raise ValueError("expected an object with keys " + ", ".join(keys))
    return j


def _nest(xs: Sequence[Any]) -> Any:
    out: Any = None
    first = True
    for x in reversed(xs):
        out = x if first else (x, out)
        first = False
    return out


def _unnest(n: int, w: Any) -> Tuple[Any, ...]:
    out = []
    for i in range(n):
        if i == n - 1:
            out.append(w)
        else:
            out.append(w[0])
            w = w[1]
    return tuple(out)


def _inject(i: int, n: int, x: Any) -> Any:
    out = x if i == n - 1 else (0, x)
    for _ in range(i):
        out = (1, out)
    return out


def _project(n: int, w: Any) -> Tuple[int, Any]:
    i = 0
    while i < n - 1:
        if w[0] == 0:
            return i, w[1]
        w = w[1]
        i += 1
    return i, w


def _dec(d: Any, j: Any) -> Any:
    """JSON value format of the fixtures -> internal value; malformed input
    (extra keys, negative Nat, unknown tags) raises ValueError."""
    k = d[0]
    if k == "nat" or k == "int":
        key = "$nat" if k == "nat" else "$int"
        s = _obj(j, (key,))[key]
        if type(s) is not str or not _DECIMAL.fullmatch(s) or (k == "nat" and s.startswith("-")):
            raise ValueError('expected {"' + key + '": decimal string}')
        return int(s)
    if k == "bool":
        if type(j) is not bool:
            raise ValueError("expected boolean")
        return j
    if k == "unit":
        if j is not None:
            raise ValueError("expected null")
        return None
    if k == "enum":
        if type(j) is not str or j not in d[1]:
            raise ValueError("bad enum value")
        return j
    if k == "prod":
        if type(j) is not list or len(j) != 2:
            raise ValueError("expected pair")
        return (_dec(d[1], j[0]), _dec(d[2], j[1]))
    if k == "sum":
        o = _obj(j, ("_tag", "value"))
        if o["_tag"] == "Inl":
            return (0, _dec(d[1], o["value"]))
        if o["_tag"] == "Inr":
            return (1, _dec(d[2], o["value"]))
        raise ValueError("bad sum")
    if k == "option":
        if type(j) is dict and len(j) == 1 and j.get("_tag") == "None":
            return None
        o = _obj(j, ("_tag", "value"))
        if o["_tag"] != "Some":
            raise ValueError("bad option")
        return (_dec(d[1], o["value"]),)
    if k == "result":
        if type(j) is dict and j.get("_tag") == "Ok":
            return (True, _dec(d[2], _obj(j, ("_tag", "value"))["value"]))
        if type(j) is dict and j.get("_tag") == "Error":
            return (False, _dec(d[1], _obj(j, ("_tag", "error"))["error"]))
        raise ValueError("bad result")
    if k == "list":
        if type(j) is not list:
            raise ValueError("expected array")
        return tuple([_dec(d[1], x) for x in j])
    if k == "rec":
        o = _obj(j, d[1])
        return _nest([_dec(c, o[f]) for f, c in zip(d[1], d[2])])
    if k == "var":
        n = len(d[2])
        i = 0
        while i < n - 1:
            o = _obj(j, ("_tag", "value"))
            if o["_tag"] == "Inl":
                return _inject(i, n, _dec(d[2][i], o["value"]))
            if o["_tag"] != "Inr":
                raise ValueError("bad variant")
            j = o["value"]
            i += 1
        return _inject(i, n, _dec(d[2][i], j))
    raise ValueError("bad descriptor")


def _enc(d: Any, w: Any) -> Any:
    """Internal value -> JSON value format of the fixtures."""
    k = d[0]
    if k == "nat":
        return {"$nat": str(w)}
    if k == "int":
        return {"$int": str(w)}
    if k == "bool" or k == "enum":
        return w
    if k == "unit":
        return None
    if k == "prod":
        return [_enc(d[1], w[0]), _enc(d[2], w[1])]
    if k == "sum":
        return {"_tag": "Inl", "value": _enc(d[1], w[1])} if w[0] == 0 else {"_tag": "Inr", "value": _enc(d[2], w[1])}
    if k == "option":
        return {"_tag": "None"} if w is None else {"_tag": "Some", "value": _enc(d[1], w[0])}
    if k == "result":
        return {"_tag": "Ok", "value": _enc(d[2], w[1])} if w[0] else {"_tag": "Error", "error": _enc(d[1], w[1])}
    if k == "list":
        return [_enc(d[1], x) for x in w]
    if k == "rec":
        return {f: _enc(c, x) for f, c, x in zip(d[1], d[2], _unnest(len(d[1]), w))}
    if k == "var":
        n = len(d[2])
        i, x = _project(n, w)
        out = _enc(d[2][i], x)
        if i < n - 1:
            out = {"_tag": "Inl", "value": out}
        for _ in range(i):
            out = {"_tag": "Inr", "value": out}
        return out
    raise ValueError("bad descriptor")


def _to_wire(d: Any, v: Any) -> Any:
    """Façade value -> internal value. Checks what the type hints promise
    (TypeError / ValueError otherwise); adds no semantics. Not verified."""
    k = d[0]
    if k == "nat" or k == "int":
        if type(v) is not int:
            raise TypeError("expected int, got " + type(v).__name__)
        if k == "nat" and v < 0:
            raise ValueError("a Nat must not be negative")
        return v
    if k == "bool":
        if type(v) is not bool:
            raise TypeError("expected bool, got " + type(v).__name__)
        return v
    if k == "unit":
        if v is not None:
            raise TypeError("expected None")
        return None
    if k == "enum":
        if d[2] is None:
            if v not in d[1]:
                raise ValueError("bad enum value")
            return v
        if type(v) is not d[2]:
            raise TypeError("expected " + d[2].__name__ + ", got " + type(v).__name__)
        return v.value
    if k == "prod":
        a, b = v
        return (_to_wire(d[1], a), _to_wire(d[2], b))
    if k == "sum":
        if type(v) is Inl:
            return (0, _to_wire(d[1], v.value))
        if type(v) is Inr:
            return (1, _to_wire(d[2], v.value))
        raise TypeError("expected Inl or Inr")
    if k == "option":
        if v is None:
            return None
        if type(v) is not Some:
            raise TypeError("expected Some or None")
        return (_to_wire(d[1], v.value),)
    if k == "result":
        if type(v) is Ok:
            return (True, _to_wire(d[2], v.value))
        if type(v) is Err:
            return (False, _to_wire(d[1], v.error))
        raise TypeError("expected Ok or Err")
    if k == "list":
        return tuple([_to_wire(d[1], x) for x in v])
    if k == "rec":
        if type(v) is not d[3]:
            raise TypeError("expected " + d[3].__name__ + ", got " + type(v).__name__)
        return _nest([_to_wire(c, getattr(v, a)) for c, a in zip(d[2], d[4])])
    if k == "var":
        n = len(d[2])
        for i in range(n):
            if type(v) is d[2][i][3]:
                return _inject(i, n, _to_wire(d[2][i], v))
        raise TypeError("expected one of " + ", ".join([c[3].__name__ for c in d[2]]) + ", got " + type(v).__name__)
    raise ValueError("bad descriptor")


def _from_wire(d: Any, w: Any) -> Any:
    """Internal value -> façade value. Not verified."""
    k = d[0]
    if k == "nat" or k == "int" or k == "bool" or k == "unit":
        return w
    if k == "enum":
        return w if d[2] is None else d[2](w)
    if k == "prod":
        return (_from_wire(d[1], w[0]), _from_wire(d[2], w[1]))
    if k == "sum":
        return Inl(_from_wire(d[1], w[1])) if w[0] == 0 else Inr(_from_wire(d[2], w[1]))
    if k == "option":
        return None if w is None else Some(_from_wire(d[1], w[0]))
    if k == "result":
        return Ok(_from_wire(d[2], w[1])) if w[0] else Err(_from_wire(d[1], w[1]))
    if k == "list":
        return tuple([_from_wire(d[1], x) for x in w])
    if k == "rec":
        return d[3](*[_from_wire(c, x) for c, x in zip(d[2], _unnest(len(d[2]), w))])
    if k == "var":
        i, x = _project(len(d[2]), w)
        return _from_wire(d[2][i], x)
    raise ValueError("bad descriptor")
