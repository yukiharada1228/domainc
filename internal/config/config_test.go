package config

import (
	"errors"
	"testing"
)

func TestParseTemplate(t *testing.T) {
	c, err := Parse([]byte(Template("Domain.Order", "compiler")))
	if err != nil || c.Entry != "Domain.Order" || c.CompilerDir != "compiler" || c.OutputDir != "generated" {
		t.Fatalf("%+v %v", c, err)
	}
}

func TestParseRejects(t *testing.T) {
	bad := map[string]string{
		"unknown key":     "[project]\nentri = \"x\"\n",
		"unknown section": "[build]\n",
		"duplicate":       "[project]\nentry = \"a\"\nentry = \"b\"\n",
		"bad value":       "[project]\nentry = x\n",
		"array table":     "[[project]]\n",
		"schema":          "schema_version = 2\n",
		"mode":            "[compiler]\nverification = \"lenient\"\n",
		"target":          "[output]\ntarget = \"rust\"\n",
		"string int":      "schema_version = \"1\"\n",
		"no equals":       "[project]\nentry\n",
		"plus int":        "schema_version = +1\n",
		"leading zero":    "schema_version = 01\n",
		"go escape":       "[project]\nentry = \"\\x41\"\n",
		"dup section":     "[project]\n[output]\n[project]\n",
		"root":            "[project]\nroot = \"src\"\n",
	}
	for name, in := range bad {
		if _, err := Parse([]byte(in)); !errors.Is(err, ErrConfig) {
			t.Errorf("%s: expected ErrConfig, got %v", name, err)
		}
	}
}

func TestComments(t *testing.T) {
	c, err := Parse([]byte("# top\n[project]\nentry = \"A#B\" # trailing\n"))
	if err != nil || c.Entry != "A#B" {
		t.Fatalf("%+v %v", c, err)
	}
}

func TestEscapedBackslashAndComment(t *testing.T) {
	c, err := Parse([]byte("[compiler]\ndir = \"C:\\\\\" # x\n"))
	if err != nil || c.CompilerDir != `C:\` {
		t.Fatalf("%q %v", c.CompilerDir, err)
	}
}
