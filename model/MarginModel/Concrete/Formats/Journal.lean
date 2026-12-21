/-
# Formats: journals, owners, approvals

The journal is what a run commits: RISC Zero commits `CE(J)` as the receipt's journal.
`CE(J)` is the magic `"MJ1"`, then the fields in the order of `Journal`. Owners are hashes
of ML-DSA-87 public keys; an approval signs the purpose's domain and `journal_hash(J)`.

Results: a journal reads back one way (`Codec Journal`); different purposes or different
journals give different signed messages, unless the two journals' hash inputs collide
(`approvalMsg_inj`); so do different owner keys (`owner_inj`).
-/
module

public import MarginModel.Concrete.Formats.Hash

@[expose] public section

namespace MarginModel.Formats

/-- A kernel ID: upstream name, release, git commit, hash of Margin's patches (zeros if
none), hash of the kernel's configuration in the image (with its built-in names). -/
structure KernelId where
  name : String
  version : String
  source : Fixed 20
  patches : Digest
  config : Digest

instance : Codec KernelId where
  enc k := enc k.name ++ enc k.version ++ enc k.source ++ enc k.patches ++ enc k.config
  unamb {a a' r r'} h := by
    cases a; cases a'; peel; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp

/-- A journal. `uses` holds `(iface_root, module, owner)`. -/
structure Journal where
  selfId : Digest
  kernels : List KernelId
  envRoot : Digest
  owner : Digest
  uses : List (Digest × String × Digest)
  module : String
  isPublic : Bool
  note : String
  ifaceRoot : Digest
  ifaceSize : ℕ

/-- `"MJ1"`. -/
def magic : Bytes := [0x4d, 0x4a, 0x31]

instance : Codec Journal where
  enc j := magic ++ enc j.selfId ++ enc j.kernels ++ enc j.envRoot ++ enc j.owner ++
    enc j.uses ++ enc j.module ++ enc j.isPublic ++ enc j.note ++ enc j.ifaceRoot ++
    enc j.ifaceSize
  unamb {a a' r r'} h := by
    cases a; cases a'
    simp only [magic] at h; peel
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp

/-- A canonical journal: `kernels` and `uses` strictly sorted by their encodings. -/
def Journal.Canonical (J : Journal) : Prop :=
  StrictlySorted enc J.kernels ∧ StrictlySorted enc J.uses

variable (sha : Bytes → Digest)

/-- `patches` of a kernel ID: Margin's patches to the upstream source, each `(file name,
contents)`, strictly sorted by the file name's UTF-8 bytes; zeros if there are none. -/
def patchesHash (patches : List (String × Bytes)) : Digest :=
  if patches = [] then ⟨List.replicate 32 0, by simp⟩
  else hashOf sha "ce1/kernel-patches" (enc patches)

/-- `config` of a kernel ID: the kernel's configuration in the image (its bytes, as
compiled in) and its built-in names (K3), in Lean's text form, strictly sorted by their
UTF-8 bytes. -/
def configHash (config : Bytes) (builtins : List String) : Digest :=
  hashOf sha "ce1/kernel-config" (enc config ++ enc builtins)

def journalHash (J : Journal) : Digest := hashOf sha "ce1/journal" (enc J)

/-- `owner = H("ce1/owner/ml-dsa-87" ‖ pk)`; ML-DSA-87 public keys are 2592 bytes. -/
def ownerId (pk : Fixed 2592) : Digest := hashOf sha "ce1/owner/ml-dsa-87" (enc pk)

/-- The two purposes of an approval (the model's `Purpose`). -/
inductive Purpose where
  | publish | cite
  deriving DecidableEq

def Purpose.domain : Purpose → String
  | .publish => "ce1/publish/v1"
  | .cite => "ce1/cite/v1"

/-- What an owner signs (ML-DSA-87, pure, empty context) to approve `J` for purpose `p`. -/
def approvalMsg (p : Purpose) (J : Journal) : Bytes := enc p.domain ++ enc (journalHash sha J)

variable {sha}

theorem owner_inj {pk pk' : Fixed 2592} (h : ownerId sha pk = ownerId sha pk') :
    pk = pk' ∨ CollisionIn sha
      {hashIn "ce1/owner/ml-dsa-87" (enc pk), hashIn "ce1/owner/ml-dsa-87" (enc pk')} :=
  hashOf_enc_inj h

/-- One signed message, one purpose and one journal (or a collision). -/
theorem approvalMsg_inj {p p' : Purpose} {J J' : Journal}
    (h : approvalMsg sha p J = approvalMsg sha p' J') :
    p = p' ∧ (J = J' ∨ CollisionIn sha {hashIn "ce1/journal" (enc J), hashIn "ce1/journal" (enc J')}) := by
  simp only [approvalMsg, enc_append_eq, enc_eq] at h
  obtain ⟨hp, hJ⟩ := h
  refine ⟨?_, hashOf_enc_inj hJ⟩
  cases p <;> cases p' <;> simp_all [Purpose.domain]

end MarginModel.Formats
