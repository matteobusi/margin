# Trust lists

A verifier accepts a receipt only against two lists it trusts:

- `checkers.json`: accepted guest image IDs, `[{"name", "image_id", "status", "rebuild"}]`;
- `envs.json`: accepted environment roots, `[{"name", "env_root", "rebuild", ...}]`.

Margin defines the format and checks it; which entries the lists contain, and who signs
them, is decided where the lists are published.

## Signatures (k of n)

Each signer rebuilds every entry independently (`rebuild`), then signs the exact bytes of
the list file: ML-DSA-87 (FIPS 204), pure, empty context, in a file next to the list named
`<list>.ml-dsa-87.sig` or `<list>.<signer>.ml-dsa-87.sig`. This is the same format as
release signatures (`margin-envbuild release-sign <key> <list>`); OpenSSL 3.5+ checks it:

```bash
openssl pkeyutl -verify -pubin -inkey signer.pem -rawin -in checkers.json -sigfile checkers.json.ml-dsa-87.sig
```

A verifier chooses a set of signers, a JSON file
`[{"name": "...", "pem": "-----BEGIN PUBLIC KEY-----\n..."}]`, and a threshold `k`, and
accepts a list only if at least `k` distinct signers from the set signed it:

```bash
margin verify --checkers checkers.json --envs envs.json --signers signers.json --threshold 2 receipt.bin
```

(`margin-verify receipt` takes the same options.) Without `--signers`, the lists are used
as given, unchecked: the built-in lists of a release binary are covered by the release
signature.

Today `n = 1`: the maintainer, with the release key (`web/public/signers.json`). The
threshold rises as independent rebuilders join (`docs/legacy/roadmap.md`, Phase 0.3).
