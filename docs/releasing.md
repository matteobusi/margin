# Releasing

`prove.sh` names each file that it downloads by its SHA-256, and the verifier names the program and the
environments that it accepts. So a release has an order.

0. **The upstreams.** `python3 scripts/check-upstreams.py --advisories` must find nothing. (CI also runs it every day.)
1. **The entries.** If the guest or the environments changed, run `margin-lists pin` (see
   [`../shell/README.md`](../shell/README.md)), and put its `config.json` and `pinned.json` in
   `shell/verifier/release/`. A second, clean build must give the same image ID.
   Keep the entries of older programs, after the new one. If an old program has a flaw, set its `status` to `revoked` and say
   why in `status_reason`: the verifier shows it to whoever checks an old receipt.
   For another Lean version, add its entry (`margin-lists env`) to `envs`, its pair to `pairs`, and its
   kernel to the one clause of `env_require`. For a Mathlib, add also a line to `MATHLIB` in `prove.sh`.
2. **The tag.** Set `TAG` in `web/public/prove.sh`, and the same name in `web/public/agent.md` and
   `docs/release-notes.md`. Push the tag. The workflow `release` builds the three files, checks the guest
   against the entry, and makes a **draft** pre-release. (Run by hand on a branch, it only builds.)
3. **Try the draft's files.** Download them, put their hashes in `prove.sh`, and run it with
   `MARGIN_BASE=file://DIRECTORY`: the check, and a proof on a GPU.
   For each environment of packages, add its index to the draft by hand (`gh release upload TAG
   mathlib-VERSION.index`): `margin-lists env` made it with the entry, and the workflow does not. `MATHLIB` in
   `prove.sh` has its commit and its SHA-256.
4. **Publish** the draft.
5. **The website.** Commit the hashes to `prove.sh` and push to `main`: the workflow `deploy` builds the site
   with the browser's verifier. The build stops if a hash is missing, or if the pages, `prove.sh` and
   `agent.md` do not agree with the entries.

The site: `cd web && npm ci && npm run wasm && npm run build && npx vite preview`. Before the hashes
exist, set `MARGIN_DRAFT=1`. It is static, on GitHub Pages, at <https://lean-margin.dev>.
