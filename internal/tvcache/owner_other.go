//go:build !unix

package tvcache

import "io/fs"

// ownedByMe cannot be established here: the cache is never trusted.
func ownedByMe(fs.FileInfo) bool { return false }
