# Releasing

`prove.sh` names each file that it downloads by its SHA-256, and the verifier names the program and the
environments that it accepts. So a release has an order.

1. **The entries.** If the guest or the environments changed, run `margin-lists pin` (see
   [`../shell/README.md`](../shell/README.md)), and put its `config.json` and `pinned.json` in
   `shell/verifier/release/`. A second, clean build must give the same image ID.
   For another Lean version, add its entry (`margin-lists env`) to `envs`, its pair to `pairs`, and its
   kernel to the one clause of `env_require`.
2. **The tag.** Set `TAG` in `web/public/prove.sh`, and the same name in `web/public/agent.md` and
   `docs/release-notes.md`. Push the tag. The workflow `release` builds the three files, checks the guest
   against the entry, and makes a **draft** pre-release. (Run by hand on a branch, it only builds.)
3. **Try the draft's files.** Download them, put their hashes in `prove.sh`, and run it with
   `MARGIN_BASE=file://DIRECTORY`: the check, and a proof on a GPU.
4. **Publish** the draft.
5. **The website.** Commit the hashes to `prove.sh` and push to `main`: the workflow `deploy` builds the site
   with the browser's verifier. The build stops if a hash is missing, or if the pages, `prove.sh` and
   `agent.md` do not agree with the entries.

The site: `cd web && npm ci && npm run wasm && npm run build && npx vite preview`. Before the hashes
exist, set `MARGIN_DRAFT=1`. It is static, on GitHub Pages, at <https://lean-margin.dev>.
