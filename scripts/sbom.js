// #304: writes the package SBOM (CycloneDX 1.5, no timestamps) to stdout.
// The values come from environment variables and are written with
// JSON.stringify, so quotes, backslashes and "$" in them stay as they are
// (the SBOM used to be an unquoted shell here-document).
"use strict";
const need = (k) => {
  const v = process.env[k];
  if (v === undefined || v === "") { process.stderr.write(`sbom.js: ${k} is not set\n`); process.exit(2); }
  return v;
};
const version = need("SBOM_VERSION"), leanVer = need("SBOM_LEAN_VER"), leanPin = need("SBOM_LEAN_PIN");
const gmpVer = need("SBOM_GMP_VER"), gmpLib = need("SBOM_GMP_LIB");
const gmpLibSha = need("SBOM_GMP_LIB_SHA"), gmpSrcSha = need("SBOM_GMP_SRC_SHA"), gover = need("SBOM_GOVER");
const lic = (id) => [{ license: { id } }];
const gmpUrl = `https://gmplib.org/download/gmp/gmp-${gmpVer}.tar.xz`;
const sbom = {
  bomFormat: "CycloneDX",
  specVersion: "1.5",
  version: 1,
  metadata: { component: { type: "application", name: "domainc", version, licenses: lic("Apache-2.0") } },
  components: [
    { type: "library", name: "lean4 (runtime statically linked into domainc-worker; .olean libraries)",
      version: leanVer, purl: `pkg:github/leanprover/lean4@v${leanVer}`, licenses: lic("Apache-2.0") },
    { type: "library", name: "GNU MP (GMP), dynamically linked, bundled in compiler/.lake/gmp/lib (ADR-0061)",
      version: gmpVer, purl: `pkg:generic/gmp@${gmpVer}?download_url=${gmpUrl}`,
      licenses: [{ expression: "LGPL-3.0-or-later OR GPL-2.0-or-later" }],
      hashes: [{ alg: "SHA-256", content: gmpLibSha }],
      externalReferences: [
        { type: "distribution", url: gmpUrl, hashes: [{ alg: "SHA-256", content: gmpSrcSha }] },
        { type: "license", url: "third_party/gmp/COPYING.LESSERv3" } ],
      properties: [
        { name: "domainc:linking", value: "dynamic" },
        { name: "domainc:bundled-file", value: `compiler/.lake/gmp/lib/${gmpLib}` },
        { name: "domainc:notice", value: "third_party/gmp/NOTICE.md" },
        { name: "domainc:source-modified", value: "no" } ] },
    { type: "library", name: "libuv, statically linked via the Lean runtime", licenses: lic("MIT") },
    { type: "library", name: "mimalloc, statically linked via the Lean runtime", licenses: lic("MIT") },
    { type: "library", name: "go standard library", version: gover,
      purl: `pkg:golang/std@${gover}`, licenses: lic("BSD-3-Clause") },
  ],
  properties: [
    { name: "domainc:go-module-dependencies", value: "none" },
    { name: "domainc:runtime-requirement", value: `Lean toolchain ${leanPin} via elan (not bundled)` },
    { name: "domainc:generated-code-dependencies", value: "none" },
  ],
};
process.stdout.write(JSON.stringify(sbom, null, 2) + "\n");
