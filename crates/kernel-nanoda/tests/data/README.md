# Test fixtures

Prover inputs made by `margin prepare` from `Demo.lean` (Lean v4.36.0) over the Lean
v4.36.0 `Init` environment (`env_root` `4294b723…`, see `zkvm/host/lists/envs.json`):

```bash
lean Demo.lean -o Demo.olean
LEAN_PATH=.:$(lean --print-libdir) margin export Demo demo.ndjson double_comm bad_claim
margin prepare lean-v4.36.0-init.cache demo.ndjson double_comm.input.bin double_comm
margin prepare lean-v4.36.0-init.cache demo.ndjson bad_claim.input.bin bad_claim
```

Used by `../adversarial.rs`. Regenerate them when the input format (`INP5`) changes.
