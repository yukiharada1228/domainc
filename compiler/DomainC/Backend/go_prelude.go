import (
	"fmt"
	"math/big"
	"regexp"
)

type Pair[A, B any] struct {
	Fst A
	Snd B
}

type Sum[A, B any] struct {
	Right bool
	L     A
	R     B
}

type Option[T any] struct {
	Some bool
	V    T
}

type Result[T, E any] struct {
	Ok  bool
	V   T
	Err E
}

func bigAdd(a, b *big.Int) *big.Int { return new(big.Int).Add(a, b) }
func bigSub(a, b *big.Int) *big.Int { return new(big.Int).Sub(a, b) }
func bigMul(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) }
func bigNeg(a *big.Int) *big.Int    { return new(big.Int).Neg(a) }

// natSub is Lean's saturating Nat subtraction.
func natSub(a, b *big.Int) *big.Int {
	if a.Cmp(b) < 0 {
		return big.NewInt(0)
	}
	return new(big.Int).Sub(a, b)
}

func mustBig(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic("domainc: bad literal")
	}
	return v
}

var decimal = regexp.MustCompile(`^(0|-?[1-9][0-9]*)$`)

func exactObj(j any, keys []string) (map[string]any, bool) {
	m, ok := j.(map[string]any)
	if !ok || len(m) != len(keys) {
		return nil, false
	}
	for _, k := range keys {
		if _, ok := m[k]; !ok {
			return nil, false
		}
	}
	return m, true
}

func tagged(j any, field string) (map[string]any, string, bool) {
	m, ok := exactObj(j, []string{"_tag", field})
	if !ok {
		return nil, "", false
	}
	t, ok := m["_tag"].(string)
	return m, t, ok
}

func decodeBig(j any, key string, signed bool) (*big.Int, error) {
	m, ok := exactObj(j, []string{key})
	if !ok {
		return nil, fmt.Errorf("expected {%q: decimal string}", key)
	}
	s, ok := m[key].(string)
	if !ok || !decimal.MatchString(s) || (!signed && s[0] == '-') {
		return nil, fmt.Errorf("expected {%q: decimal string}", key)
	}
	return mustBig(s), nil
}
