import LeanSVM.Svm.ElfStepProof
import LeanSVM.Verify.TransactionStepWhere

/-!
# One theorem: what `CertifiedElf` carries from a program to the bytes of its `.so` (`lean-svm#173`)

Promises speak of steps, histories, attempts and called programs of a Lean program. `elf_carries` says that each of
these words, with the program's part run by the machine on the bytes, gives the word about the Lean program. So a
promise proved about the Lean program holds of the bytes, with no further text about the program.

A promise is any `Prop`, so this is a theorem about the words, not one statement per promise. A sentence about the
program's text or about a function inside it is not about any of these words and is not carried.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.SBPF.AssembleSound LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Verify

/-! ## The words, for the bytes -/

/-- `Reached`, with the program's part run by the machine on the bytes of `so`. -/
def ElfReached (so : ByteArray) (d : Deployment) (c : Chain) : Prop :=
  d.progId ≠ systemProgId ∧ ∃ c₀ history, StartsNew d.progId c₀ ∧ HistoryPath (ElfStep so d) c₀ history c

section
variable {entry : Ptr → SolanaM Unit} {op op₁ op₂ : UInt8} {n n₁ n₂ : Nat}

/-- `Stepped` with the machine. -/
def ElfStepped (so : ByteArray) (dep : Deployment) (d : Attempt entry op n) : Prop :=
  d.pid = dep.progId ∧ ElfStep so dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed

/-- `Later` with the machine. -/
def ElfLater (so : ByteArray) (dep : Deployment) (d₁ : Attempt entry op₁ n₁) (d₂ : Attempt entry op₂ n₂) : Prop :=
  ElfReached so dep d₁.c ∧ ElfStepped so dep d₁ ∧ ElfStepped so dep d₂ ∧
    ∃ between, HistoryPath (ElfStep so dep) d₁.committed between d₂.c

/-- `InRow` with the machine. -/
def ElfInRow (so : ByteArray) (dep : Deployment) : Chain → List (Attempt entry op n) → Chain → Prop
  | c, [], c' => ∃ between, HistoryPath (ElfStep so dep) c between c'
  | c, d :: ds, c' => (∃ between, HistoryPath (ElfStep so dep) c between d.c) ∧ ElfStepped so dep d ∧
      ElfInRow so dep d.committed ds c'
end

/-- `EntryStepWhere` with the machine. -/
def ElfStepWhere (so : ByteArray) (d : Deployment) (good : VerifyCpiHandler → List (List UInt8) → Prop) (c : Chain)
    (e : TxEntry) (c' : Chain) : Prop :=
  match e with
  | .ours metas signers data calls => ∃ cpi linked returns z, good cpi linked ∧
      ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers ∧
      ElfRan so c metas signers data d.progId cpi linked returns z ∧ z.finalHost.cpiCalls = calls ∧
      c' = commitIx c metas signers (machineSvmState z)
  | .other p => ElfStep so d c (.other p) c'

/-- `Deployed` for any notion of "one instruction of the program ran". -/
def DeployedBy (ran : List UInt8 → List (Pubkey × Bool × Bool) → Chain → Chain → Prop) (program : Pubkey)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Prop :=
  pubkeyToBytes program ∈ linked ∧
  ∀ mem inv mem' data accounts c₁, Presents mem inv program data accounts c₁ → cpi mem inv = (0, mem') →
    ∃ c₀ c', SameContents accounts c₀ c₁ ∧ c₀.sysvars = c₁.sysvars ∧
      ran data accounts c₀ c' ∧ WrittenBack mem' inv accounts c' ∧
      ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true →
        (memReadU64 mem' (info.lamportsPtr + 8)).toNat = (c'.acctOrEmpty a.1).data.size ∧
        ∀ other ∈ inv.infos, other.lamportsPtr = info.lamportsPtr →
          memReadU64 mem' (other.infoPtr + 16) = memReadU64 mem' (info.lamportsPtr + 8)

/-- `Deployed` is `DeployedBy` with a run of the Lean program. -/
theorem deployed_eq_deployedBy (program : Pubkey) (entry : Ptr → SolanaM Unit) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8)) :
    Deployed program entry cpi linked = DeployedBy (CalleeRan program entry) program cpi linked :=
  rfl

/-- Everything that `CertifiedElf so entry` carries from the Lean program to the bytes. -/
structure ElfCarries (so : ByteArray) (entry : Ptr → SolanaM Unit) : Prop where
  step : ∀ d : Deployment, d.entrypoint = entry → ∀ c e c', ElfStep so d c e c' → EntryStep d c e c'
  stepWhere : ∀ d : Deployment, d.entrypoint = entry → ∀ good c e c',
    ElfStepWhere so d good c e c' → EntryStepWhere d good c e c'
  history : ∀ d : Deployment, d.entrypoint = entry → ∀ c es c',
    HistoryPath (ElfStep so d) c es c' → HistoryPath (EntryStep d) c es c'
  reached : ∀ d : Deployment, d.entrypoint = entry → ∀ c, ElfReached so d c → Reached entry d c
  stepped : ∀ dep : Deployment, dep.entrypoint = entry → ∀ {op n} (d : Attempt entry op n),
    ElfStepped so dep d → Stepped dep d
  later : ∀ dep : Deployment, dep.entrypoint = entry → ∀ {op₁ op₂ n₁ n₂} (d₁ : Attempt entry op₁ n₁)
    (d₂ : Attempt entry op₂ n₂), ElfLater so dep d₁ d₂ → Later dep d₁ d₂
  inRow : ∀ dep : Deployment, dep.entrypoint = entry → ∀ {op n} c (ds : List (Attempt entry op n)) c',
    ElfInRow so dep c ds c' → InRow dep c ds c'
  ran : ∀ {op n} (d : Attempt entry op n) z, ElfRan so d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns z →
    d.ok ∧ d.calls = z.finalHost.cpiCalls ∧ d.committed = commitIx d.c d.metas d.sg (machineSvmState z)
  /-- A call that succeeds in the model succeeds on the bytes. -/
  goesThrough : ∀ {op n} (d : Attempt entry op n), d.ok → SeesOnlyTheCall d.cpi d.returns →
    ∃ z, ElfRan so d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns z
  deployed : ∀ program cpi linked, DeployedBy (ElfCalleeRan so program) program cpi linked →
    Deployed program entry cpi linked

/-! ## The proofs -/

variable {so : ByteArray} {entry : Ptr → SolanaM Unit}

theorem elf_carries (same : CertifiedElf so entry) : ElfCarries so entry := by
  have step : ∀ d : Deployment, d.entrypoint = entry → ∀ c e c', ElfStep so d c e c' → EntryStep d c e c' :=
    fun d is c e c' run => elfStep_sound so d (is ▸ same) c e c' run
  have history : ∀ d : Deployment, d.entrypoint = entry → ∀ c es c',
      HistoryPath (ElfStep so d) c es c' → HistoryPath (EntryStep d) c es c' :=
    fun d is _ _ _ run => elf_history (is ▸ same) run
  have reached : ∀ d : Deployment, d.entrypoint = entry → ∀ c, ElfReached so d c → Reached entry d c := by
    intro d is c ⟨notSystem, c₀, es, new, run⟩
    exact ⟨is, notSystem, c₀, es, new, history d is _ _ _ run⟩
  have stepped : ∀ dep : Deployment, dep.entrypoint = entry → ∀ {op n} (d : Attempt entry op n),
      ElfStepped so dep d → Stepped dep d :=
    fun dep is _ _ _ run => ⟨run.1, step dep is _ _ _ run.2⟩
  have ran : ∀ {op n} (d : Attempt entry op n) z,
      ElfRan so d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns z →
      d.ok ∧ d.calls = z.finalHost.cpiCalls ∧ d.committed = commitIx d.c d.metas d.sg (machineSvmState z) :=
    fun d z run => (elf_attempt so entry _ _ same d).1 z run
  refine
    { step, history, reached, stepped, ran, stepWhere := ?_, later := ?_, inRow := ?_, goesThrough := ?_,
      deployed := ?_ }
  · intro d is good c e c' run
    cases e with
    | ours metas signers data calls =>
      obtain ⟨cpi, linked, returns, z, holds, signed, run, rfl, rfl⟩ := run
      obtain ⟨post, ok, calls, accepted, commit⟩ := (show CertifiedElf so d.entrypoint from is ▸ same).source run
      exact ⟨cpi, linked, returns, post, holds, run.solana.policy, signed, run.solana.bounds, run.solana.unlinked,
        ok, calls, commit.symm, accepted⟩
    | other p => exact step d is _ _ _ run
  · intro dep is _ _ _ _ d₁ d₂ ⟨before, first, second, between, run⟩
    exact ⟨reached dep is _ before, stepped dep is _ first, stepped dep is _ second, between,
      history dep is _ _ _ run⟩
  · intro dep is op n c ds c' run
    induction ds generalizing c with
    | nil =>
      obtain ⟨between, run⟩ := run
      exact ⟨between, history dep is _ _ _ run⟩
    | cons d ds ih =>
      obtain ⟨⟨between, path⟩, made, rest⟩ := run
      exact ⟨⟨between, history dep is _ _ _ path⟩, stepped dep is d made, ih _ rest⟩
  · intro op n d ok sees
    obtain ⟨post, run, accepted⟩ := ok
    have solana : SolanaFacts d.pid d.cpi d.linked d.returns d.c d.metas d.sg d.ix :=
      ⟨d.policy, d.unlinked, sees, d.fits⟩
    obtain ⟨z, halts, rc, _, holds⟩ := same.elf solana run
    exact ⟨z, solana, halts, rc, (holds accepted).1⟩
  · intro program cpi linked deployed
    refine ⟨deployed.1, fun mem inv mem' data accounts c₁ shown answered => ?_⟩
    obtain ⟨c₀, c', contents, clock, run, rest⟩ := deployed.2 mem inv mem' data accounts c₁ shown answered
    exact ⟨c₀, c', contents, clock, elf_callee so entry same _ _ _ _ _ run, rest⟩

end LeanSVM.Svm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.deployed_eq_deployedBy"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elf_carries"
