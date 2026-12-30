package cli

import (
	"errors"
	"testing"
)

// #322: on first use elan fetches the toolchain and prints its own lines
// before the tool's; doctor shows the version line, and the pass/fail
// condition is unchanged.
func TestDoctorStatusShowsVersionAfterElanLog(t *testing.T) {
	const elan = "info: downloading https://releases.lean-lang.org/lean4/v4.24.0/lean-4.24.0-linux.tar.zst\ninfo: installing /root/.elan/toolchains/leanprover--lean4---v4.24.0\n"
	const leanVer = "Lean (version 4.24.0, x86_64-unknown-linux-gnu, commit 797c613, Release)"
	const lakeVer = "Lake version 5.0.0-src+797c613 (Lean version 4.24.0)"

	cases := []struct {
		name, out string
		err       error
		lake      bool
		wantOK    bool
		wantShown string
	}{
		{"lean after elan's log", elan + leanVer + "\n", nil, false, true, leanVer},
		{"lean, no log", leanVer + "\n", nil, false, true, leanVer},
		{"lean, other version", elan + "Lean (version 4.23.0, x86_64, Release)\n", nil, false, false, "info: downloading https://releases.lean-lang.org/lean4/v4.24.0/lean-4.24.0-linux.tar.zst"},
		{"lean, no version line", "something else\nmore\n", nil, false, false, "something else"},
		{"lean, fails", elan + leanVer, errors.New("exit status 1"), false, false, "exit status 1"},
		{"lake after elan's log", elan + lakeVer + "\n", nil, true, true, lakeVer},
		{"lake, no version line", "odd output\n", nil, true, true, "odd output"},
		{"lake, fails", elan + lakeVer, errors.New("exec: \"lake\": executable file not found in $PATH"), true, false, "exec: \"lake\": executable file not found in $PATH"},
	}
	for _, c := range cases {
		var ok bool
		var shown string
		if c.lake {
			ok, shown = lakeStatus(c.out, c.err)
		} else {
			ok, shown = leanStatus(c.out, c.err, "4.24.0")
		}
		if ok != c.wantOK || shown != c.wantShown {
			t.Errorf("%s: got (%v, %q), want (%v, %q)", c.name, ok, shown, c.wantOK, c.wantShown)
		}
	}
}
