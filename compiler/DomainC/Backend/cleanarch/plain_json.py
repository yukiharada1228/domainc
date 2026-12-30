# Plain JSON for the outside of the application: requests the controller
# accepts and view models the presenter returns. Nat and Int are decimal
# strings on output (a JSON number is also accepted on input when it is a
# safe integer); enums are strings; records are objects; a variant is an
# object with its constructor under the tag field; an option is null or the
# value ({"some": value} when the value could itself be null).
# This is not the storage format of events: use the domain module's
# encode / decode functions (the fixtures' value format) for that.
#
# Descriptors:
#   ("nat",) ("int",) ("bool",) ("unit",) ("enum", constructors, enum class)
#   ("prod", a, b) ("sum", a, b) ("option", a, tagged) ("result", e, a) ("list", a)
#   ("rec", field names, field descriptors, dataclass, attribute names)
#   ("var", tag field, constructors, one "rec" descriptor per constructor)
import re
from typing import Any, Dict, Optional, Sequence

_DECIMAL = re.compile(r"0|-?[1-9][0-9]*")
_MAX_SAFE = 2**53 - 1


class PlainJsonError(ValueError):
    """The input is not a value of the expected type; the message names the offending field."""


def _fail(path: str, what: str) -> PlainJsonError:
    return PlainJsonError(("request" if path == "" else path) + ": " + what)


def _sub(path: str, field: str) -> str:
    return field if path == "" else path + "." + field


def _check_keys(o: Dict[str, Any], keys: Sequence[str], path: str) -> None:
    """Raises for the first problem with the keys of `o` (missing before unknown)."""
    for k in keys:
        if k not in o:
            raise _fail(path, 'missing field "' + k + '"')
    extra = sorted([k for k in o if k not in keys])
    if extra:
        raise _fail(path, 'unknown field "' + extra[0] + '"')


def _single(j: Any, key: str) -> bool:
    return type(j) is dict and len(j) == 1 and key in j


def from_plain(d: Any, j: Any, path: str = "") -> Any:
    """Plain JSON -> a value of the domain module's types; raises PlainJsonError."""
    k = d[0]
    if k == "nat" or k == "int":
        what = "expected a natural number (decimal string or integer)" if k == "nat" else "expected an integer (decimal string or integer)"
        if type(j) is str and _DECIMAL.fullmatch(j):
            n = int(j)
        elif type(j) is int and -_MAX_SAFE <= j <= _MAX_SAFE:
            n = j
        elif type(j) is float and j.is_integer() and -_MAX_SAFE <= j <= _MAX_SAFE:
            n = int(j)
        else:
            raise _fail(path, what)
        if k == "nat" and n < 0:
            raise _fail(path, what)
        return n
    if k == "bool":
        if type(j) is not bool:
            raise _fail(path, "expected true or false")
        return j
    if k == "unit":
        if j is not None:
            raise _fail(path, "expected null")
        return None
    if k == "enum":
        if type(j) is not str or j not in d[1]:
            raise _fail(path, "expected one of " + ", ".join(d[1]))
        return d[2](j)
    if k == "prod":
        if type(j) is not list or len(j) != 2:
            raise _fail(path, "expected an array of 2 elements")
        return (from_plain(d[1], j[0], path + "[0]"), from_plain(d[2], j[1], path + "[1]"))
    if k == "sum":
        if _single(j, "inl"):
            return domain.Inl(from_plain(d[1], j["inl"], _sub(path, "inl")))
        if _single(j, "inr"):
            return domain.Inr(from_plain(d[2], j["inr"], _sub(path, "inr")))
        raise _fail(path, 'expected {"inl": value} or {"inr": value}')
    if k == "option":
        if j is None:
            return None
        if not d[2]:
            return domain.Some(from_plain(d[1], j, path))
        if _single(j, "some"):
            return domain.Some(from_plain(d[1], j["some"], _sub(path, "some")))
        raise _fail(path, 'expected null or {"some": value}')
    if k == "result":
        if _single(j, "ok"):
            return domain.Ok(from_plain(d[2], j["ok"], _sub(path, "ok")))
        if _single(j, "error"):
            return domain.Err(from_plain(d[1], j["error"], _sub(path, "error")))
        raise _fail(path, 'expected {"ok": value} or {"error": value}')
    if k == "list":
        if type(j) is not list:
            raise _fail(path, "expected an array")
        return tuple([from_plain(d[1], x, path + "[" + str(i) + "]") for i, x in enumerate(j)])
    if k == "rec":
        if type(j) is not dict:
            raise _fail(path, "expected an object")
        _check_keys(j, d[1], path)
        return d[3](*[from_plain(c, j[f], _sub(path, f)) for f, c in zip(d[1], d[2])])
    if k == "var":
        if type(j) is not dict:
            raise _fail(path, "expected an object")
        tag = j.get(d[1])
        if type(tag) is not str or tag not in d[2]:
            raise _fail(_sub(path, d[1]), "expected one of " + ", ".join(d[2]))
        alt = d[3][d[2].index(tag)]
        _check_keys(j, (d[1],) + tuple(alt[1]), path)
        return alt[3](*[from_plain(c, j[f], _sub(path, f)) for f, c in zip(alt[1], alt[2])])
    raise ValueError("bad descriptor")


def to_plain(d: Any, v: Any) -> Any:
    """A value of the domain module's types -> plain JSON (json.dumps gives the text)."""
    k = d[0]
    if k == "nat" or k == "int":
        return str(v)
    if k == "bool":
        return v
    if k == "unit":
        return None
    if k == "enum":
        return v.value
    if k == "prod":
        return [to_plain(d[1], v[0]), to_plain(d[2], v[1])]
    if k == "sum":
        return {"inl": to_plain(d[1], v.value)} if type(v) is domain.Inl else {"inr": to_plain(d[2], v.value)}
    if k == "option":
        if v is None:
            return None
        return {"some": to_plain(d[1], v.value)} if d[2] else to_plain(d[1], v.value)
    if k == "result":
        return {"ok": to_plain(d[2], v.value)} if type(v) is domain.Ok else {"error": to_plain(d[1], v.error)}
    if k == "list":
        return [to_plain(d[1], x) for x in v]
    if k == "rec":
        return {f: to_plain(c, getattr(v, a)) for f, c, a in zip(d[1], d[2], d[4])}
    if k == "var":
        for ctor, alt in zip(d[2], d[3]):
            if type(v) is alt[3]:
                out = {d[1]: ctor}
                for f, c, a in zip(alt[1], alt[2], alt[4]):
                    out[f] = to_plain(c, getattr(v, a))
                return out
        raise TypeError("not a constructor of the variant: " + type(v).__name__)
    raise ValueError("bad descriptor")


def parse_request(
    id_field: str, d: Any, j: Any, command_id_field: Optional[str] = None, refusal_field: Optional[str] = None, saga_field: Optional[str] = None
) -> Any:
    """A request: an object with the aggregate id (a non-empty string) under
    `id_field` and the input fields of the "rec" descriptor `d`. With
    `command_id_field`, the request may also carry a command id (a non-empty
    string) under that name. With `refusal_field`, it may also carry a boolean
    under that name (ADR-0067: record a refusal), which needs the command id
    when true. With `saga_field`, it may also carry a saga id (a non-empty
    string, ADR-0067) under that name. Returns the input data (`d`'s dataclass:
    the aggregate id, then the fields, then the command id, the refusal flag and
    the saga id if there are any)."""
    if type(j) is not dict:
        raise _fail("", "expected an object")
    with_command_id = command_id_field is not None and command_id_field in j
    with_refusal = refusal_field is not None and refusal_field in j
    with_saga = saga_field is not None and saga_field in j
    keys = (id_field,) + tuple(d[1])
    if with_command_id and command_id_field is not None:
        keys = keys + (command_id_field,)
    if with_refusal and refusal_field is not None:
        keys = keys + (refusal_field,)
    if with_saga and saga_field is not None:
        keys = keys + (saga_field,)
    _check_keys(j, keys, "")
    ident = j[id_field]
    if type(ident) is not str or ident == "":
        raise _fail(id_field, "expected a non-empty string")
    command_id: Optional[str] = None
    if with_command_id and command_id_field is not None:
        command_id = j[command_id_field]
        if type(command_id) is not str or command_id == "":
            raise _fail(command_id_field, "expected a non-empty string")
    record_refusal = False
    if with_refusal and refusal_field is not None:
        flag = j[refusal_field]
        if type(flag) is not bool:
            raise _fail(refusal_field, "expected a boolean")
        if flag and command_id is None:
            raise _fail(refusal_field, "needs a command id")
        record_refusal = flag
    saga_id: Optional[str] = None
    if with_saga and saga_field is not None:
        saga_id = j[saga_field]
        if type(saga_id) is not str or saga_id == "":
            raise _fail(saga_field, "expected a non-empty string")
    values = [from_plain(c, j[f], f) for f, c in zip(d[1], d[2])]
    if saga_id is not None:
        return d[3](ident, *values, command_id, record_refusal, saga_id)
    if record_refusal:
        return d[3](ident, *values, command_id, True)
    if command_id is not None:
        return d[3](ident, *values, command_id)
    return d[3](ident, *values)
