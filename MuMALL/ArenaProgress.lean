import MuMALL.TransferArena
import MuMALL.TransferEquations
import MuMALL.PriorityProgress

/-! Parity progress of the actual reachable comparison arena. -/

namespace MuMALL.TransferArena.Context

open Profile TransferPartition Monitor

variable {p : Presentation} {tests : TestFamily p}

abbrev ArenaBranch (ctx : Context p tests) (v : ctx.Node) :=
  Persistence.Branch ctx.premises ctx.base v

def nodeAt {ctx : Context p tests} {v : ctx.Node}
    (b : ctx.ArenaBranch v) (n : Nat) : ctx.Node := (b.step n).1

theorem activeAt {ctx : Context p tests} {v : ctx.Node}
    (b : ctx.ArenaBranch v) (n : Nat) : active (nodeAt b n).val :=
  (b.eligible n).1

theorem dstAt {ctx : Context p tests} {v : ctx.Node}
    (b : ctx.ArenaBranch v) (n : Nat) : ctx.dst (b.step n) = nodeAt b (n + 1) :=
  b.adjacent n

theorem stepAt {ctx : Context p tests} {v : ctx.Node}
    (b : ctx.ArenaBranch v) (n : Nat) :
    p.step (nodeAt b n).val.frame.node (b.step n).2.val =
      some (nodeAt b (n + 1)).val.frame.node := by
  obtain ⟨act, t, hh⟩ := (base_iff (b.step n)).mp (b.eligible n)
  have hd := dst_of_step (b.step n) act hh
  rw [dstAt b n] at hd
  exact (congrArg (fun z : Vertex p tests => some z.frame.node) hd).symm ▸ hh

noncomputable def originalPath {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root) :
    p.PathFrom ctx.marked.node where
  vertex n := (nodeAt b n).val.frame.node
  port n := (b.step n).2.val
  starts := congrArg (fun v : ctx.Node => v.val.frame.node) b.starts
  follows := stepAt b

theorem advanceAt {ctx : Context p tests} {v : ctx.Node}
    (b : ctx.ArenaBranch v) (n : Nat) :
    (nodeAt b (n+1)).val =
      advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest (nodeAt b n).val
      (b.step n).2.val (nodeAt b (n+1)).val.frame.node := by
  have h := stepAt b n
  rw [← dstAt b n] at h ⊢
  exact dst_of_step (b.step n) (activeAt b n) h

theorem frameAt {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root) (n : Nat) :
    (nodeAt b n).val.frame =
      along ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest ctx.marked (originalPath b) n := by
  induction n with
  | zero => exact congrArg (fun v : ctx.Node => v.val.frame) b.starts
  | succ n ih =>
    change (nodeAt b (n+1)).val.frame =
      TransferPartition.advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest
        (along ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest ctx.marked (originalPath b) n)
        (b.step n).2.val (nodeAt b (n+1)).val.frame.node
    rw [← ih]
    exact congrArg Vertex.frame (advanceAt b n)

theorem negativeAt {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root) (n : Nat) :
    (nodeAt b n).val.negative =
      ⟨(true, ctx.marked), (tests (true, ctx.marked)).runFrom
        (tests (true, ctx.marked)).initial (originalPath b).word n⟩ := by
  induction n with
  | zero => exact congrArg (fun v : ctx.Node => v.val.negative) b.starts
  | succ n ih =>
    have he := congrArg Vertex.negative (advanceAt b n)
    change (nodeAt b (n+1)).val.negative =
      (nodeAt b n).val.negative.read ((nodeAt b n).val.frame.node, (b.step n).2.val) at he
    rw [he, ih]
    rfl

theorem negative_continues {ctx : Context p tests} {v : ctx.Node}
    (b : ctx.ArenaBranch v) (n : Nat) :
    continues ctx.blocked ctx.binderFormula ctx.parameter (nodeAt b n).val
      (b.step n).2.val .negative := by
  refine ⟨_, stepAt b n, ?_⟩
  have ha := activeAt b (n + 1)
  unfold active at ha
  have he := congrArg (fun v : Vertex p tests => selected v.frame) (advanceAt b n)
  change selected (nodeAt b (n+1)).val.frame =
    selected (TransferPartition.advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest
      (nodeAt b n).val.frame (b.step n).2.val (nodeAt b (n+1)).val.frame.node) at he
  rw [he, advance_selected] at ha
  exact ha

def groupKey {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root) (n : Nat) (c : Colour p) :
    Start p := ((nodeAt b n).val.frame.old c, fibre (nodeAt b n).val.frame c)

theorem positive_at_birth {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root)
    (n : Nat) (c : Colour p)
    (born : alongBorn ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest ctx.marked
      (originalPath b) n c) :
    (nodeAt b n).val.positive c = ⟨groupKey b n c, (tests (groupKey b n c)).initial⟩ := by
  cases n with
  | zero =>
    change c = 0 at born
    subst c
    have he : nodeAt b 0 = ctx.root := b.starts
    unfold groupKey
    rw [he]
    rfl
  | succ n =>
    have he := congrArg (fun v : Vertex p tests => v.positive c) (advanceAt b n)
    have hf := congrArg (fun v : Vertex p tests => (v.frame.old c, fibre v.frame c)) (advanceAt b n)
    dsimp only at he hf
    rw [show groupKey b (n+1) c = _ from hf]
    rw [he]
    have hBorn : Born ctx.blocked ctx.binderFormula ctx.parameter (nodeAt b n).val.frame
        (b.step n).2.val (nodeAt b (n+1)).val.frame.node c := by
      rw [frameAt b n]
      exact born
    rw [advance_positive_born _ _ _ _ _ _ _ _ hBorn]
    have hc := advance_birth_mode ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest
      (nodeAt b n).val.frame (b.step n).2.val (nodeAt b (n+1)).val.frame.node
    have mode : (TransferPartition.advance ctx.blocked ctx.binderFormula ctx.parameter
        ctx.greatest (nodeAt b n).val.frame (b.step n).2.val
        (nodeAt b (n+1)).val.frame.node).old c = ctx.greatest := by
      rw [hBorn.1]
      exact hc
    have hi := congrArg (fun old => Track.initial tests old (fibre
      (advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest (nodeAt b n).val
        (b.step n).2.val (nodeAt b (n+1)).val.frame.node).frame c)) mode
    exact hi.symm

theorem positive_through {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root)
    (n : Nat) (c : Colour p)
    (cont : alongContinues ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest ctx.marked
      (originalPath b) n c) :
    (nodeAt b (n+1)).val.positive c =
      ((nodeAt b n).val.positive c).read ((nodeAt b n).val.frame.node, (b.step n).2.val) := by
  have hc : TransferPartition.Continues ctx.blocked ctx.binderFormula ctx.parameter
      (nodeAt b n).val.frame (b.step n).2.val (nodeAt b (n+1)).val.frame.node c := by
    rw [frameAt b n]
    exact cont
  exact (congrArg (fun v : Vertex p tests => v.positive c) (advanceAt b n)).trans
    (advance_positive_continues _ _ _ _ _ _ _ _ hc)

theorem positive_tail {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root)
    (birth : Nat) (c : Colour p)
    (born : alongBorn ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest ctx.marked
      (originalPath b) birth c)
    (cont : ∀ n, birth ≤ n → alongContinues ctx.blocked ctx.binderFormula ctx.parameter
      ctx.greatest ctx.marked (originalPath b) n c) (j : Nat) :
    (nodeAt b (birth+j)).val.positive c =
      ⟨groupKey b birth c, (tests (groupKey b birth c)).runFrom
        (tests (groupKey b birth c)).initial ((originalPath b).suffix birth).word j⟩ := by
  induction j with
  | zero => exact positive_at_birth b birth c born
  | succ j ih =>
    rw [Nat.add_succ, ← Nat.succ_eq_add_one, Nat.succ_eq_add_one]
    rw [positive_through b (birth+j) c (cont _ (by omega)), ih]
    rfl

def BranchWitness {ctx : Context p tests} {v : ctx.Node} (b : ctx.ArenaBranch v) : Prop :=
  ∃ (r : Role p) (z : ctx.Node),
    (∃ n, ∀ m, n ≤ m → continues ctx.blocked ctx.binderFormula ctx.parameter
      (nodeAt b m).val (b.step m).2.val r) ∧
    Recurrent (fun n => nodeAt b n = z) ∧ priority z.val r % 2 = 0 ∧
    (∀ w, Recurrent (fun n => nodeAt b n = w) → priority z.val r ≤ priority w.val r)

theorem progress_root {ctx : Context p tests} (b : ctx.ArenaBranch ctx.root)
    (least : ctx.greatest = false → ctx.binderFormula.binder = some .least)
    (smaller : ∀ s a, (p.label s).rule.unfolded = some a →
        a.size < ctx.binderFormula.size → (ctx.blocked a).isSome = true)
    (correct : ∀ old s, CorrectTest
        (if old then ctx.blocked else enlarge ctx.blocked ctx.binderFormula ctx.parameter)
        s (tests (old,s))) : BranchWitness b := by
  classical
  let path := originalPath b
  let d := tests (true, ctx.marked)
  by_cases hp : Good ctx.blocked ctx.marked path
  · let test (n : Nat) (c : Colour p) := tests (groupKey b n c)
    have hcorrect (n : Nat) (c : Colour p) :
        CorrectTest
          (roleAssignment ctx.blocked ctx.binderFormula ctx.parameter
            (along ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest ctx.marked path n) c)
          ⟨path.vertex n, marksAlong ctx.blocked ctx.binderFormula ctx.parameter
            ctx.greatest ctx.marked path n c⟩ (test n c) := by
      rw [marksAlong_fibre, ← frameAt b n]
      exact correct _ _
    obtain ⟨birth, c, born, cont, accept⟩ :=
      good_supplies_accepting_group ctx.blocked ctx.binderFormula ctx.parameter
        ctx.greatest ctx.marked path hp least (fun n a => smaller (path.vertex n) a)
        test (fun n c _ => hcorrect n c)
    have hre : (fun j => priority (nodeAt b (birth+j)).val (.positive c)) =
        (test birth c).priorities (test birth c).initial (path.suffix birth).word := by
      funext j
      have he := positive_tail b birth c born cont j
      change ((nodeAt b (birth+j)).val.positive c).priority = _
      rw [he]
      rfl
    have parity : ∃ k, LeastRecurrent (fun n => priority (nodeAt b n).val (.positive c)) k ∧ k % 2 = 0 := by
      obtain ⟨k, hk, hke⟩ := accept
      rw [← hre] at hk
      exact ⟨k, (leastRecurrent_shift _ birth k).mp hk, hke⟩
    obtain ⟨z, hz, even, minimal⟩ := PriorityProgress.accepts_at_recurrent_source ctx.nodes
      (nodeAt b) (fun n => ctx.mem_nodes _) (fun v => priority v.val (.positive c)) parity
    refine ⟨.positive c, z, ⟨birth, fun n hn => ⟨_, stepAt b n, ?_⟩⟩, hz, even, minimal⟩
    rw [frameAt b n]
    exact cont n hn
  · have hn : ¬ d.Accepts path.word := fun h => hp ((correct true ctx.marked path).mp h)
    have ha := (d.accepts_complement path.word).mpr hn
    have hre : (fun n => priority (nodeAt b n).val .negative) =
        d.complement.priorities d.initial path.word := by
      funext n
      change (nodeAt b n).val.negative.priority + 1 =
        d.priority (d.complement.runFrom d.initial path.word n) + 1
      rw [negativeAt b n, d.complement_runFrom]
      rfl
    change ∃ k, LeastRecurrent (d.complement.priorities d.initial path.word) k ∧ k % 2 = 0 at ha
    rw [← hre] at ha
    obtain ⟨z, hz, even, minimal⟩ := PriorityProgress.accepts_at_recurrent_source ctx.nodes
      (nodeAt b) (fun n => ctx.mem_nodes _) (fun v => priority v.val .negative) ha
    exact ⟨.negative, z, ⟨0, fun n _ => negative_continues b n⟩, hz, even, minimal⟩

def prepend {ctx : Context p tests} {v : ctx.Node} (e : ctx.Edge)
    (ok : ctx.base e) (dst : ctx.dst e = v) (b : ctx.ArenaBranch v) : ctx.ArenaBranch e.1 where
  step
    | 0 => e
    | n+1 => b.step n
  starts := rfl
  eligible
    | 0 => ok
    | n+1 => b.eligible n
  adjacent
    | 0 => dst.trans b.starts.symm
    | n+1 => b.adjacent n

theorem witness_tail {ctx : Context p tests} {v : ctx.Node} (e : ctx.Edge)
    (ok : ctx.base e) (dst : ctx.dst e = v) (b : ctx.ArenaBranch v) :
    BranchWitness (prepend e ok dst b) → BranchWitness b := by
  rintro ⟨r, z, ⟨start, hstart⟩, hz, even, hm⟩
  refine ⟨r, z, ⟨start, fun n hn => hstart (n+1) (by omega)⟩, ?_, even, ?_⟩
  · intro n
    obtain ⟨m, hm, hit⟩ := hz (n+1)
    cases m with
    | zero => omega
    | succ m => exact ⟨m, by omega, hit⟩
  · intro w hw
    apply hm
    intro n
    obtain ⟨m, hm, hit⟩ := hw n
    exact ⟨m+1, by omega, hit⟩

private theorem dst_of_next {ctx : Context p tests} {v w : Vertex p tests}
    (reach : ctx.Reachable v) (ok : active v) (k : Fin 2)
    (h : ctx.next v k.val = some w) :
    ctx.dst (⟨v,reach⟩, k) = ⟨w,.step reach ok k h⟩ := by
  classical
  unfold dst
  simp only [dif_pos ok]
  split
  · rename_i hn
    rw [h] at hn
    contradiction
  · rename_i target ht
    exact Subtype.ext (Option.some.inj (ht.symm.trans h))

theorem progress_all {ctx : Context p tests}
    (least : ctx.greatest = false → ctx.binderFormula.binder = some .least)
    (smaller : ∀ s a, (p.label s).rule.unfolded = some a →
        a.size < ctx.binderFormula.size → (ctx.blocked a).isSome = true)
    (correct : ∀ old s, CorrectTest
        (if old then ctx.blocked else enlarge ctx.blocked ctx.binderFormula ctx.parameter)
        s (tests (old,s))) :
    ∀ v : ctx.Node, ∀ b : ctx.ArenaBranch v, BranchWitness b := by
  rintro ⟨v, hv⟩
  induction hv with
  | root => intro b; exact progress_root b least smaller correct
  | @step v w pre act port ht ih =>
    intro b
    let e : ctx.Edge := (⟨v, pre⟩, port)
    have ok : ctx.base e := ⟨act, by
      change (ctx.next v port.val).isSome = true
      rw [ht]
      rfl⟩
    have hdst := dst_of_next pre act port ht
    exact witness_tail e ok hdst b (ih (prepend e ok hdst b))

end MuMALL.TransferArena.Context

namespace MuMALL.TransferArena.Context

open Profile TransferPartition

variable {p : Presentation} {tests : TestFamily p}

theorem equations_progress (ctx : Context p tests)
    (mask : Assignment → Closed → Closed)
    (required : ctx.Node → Role p → ProofOrder)
    (solve : Persistence.Pins ctx.Node (Role p) ProofOrder → ctx.Node → Role p → ProofOrder)
    (least : ctx.greatest = false → ctx.binderFormula.binder = some .least)
    (smaller : ∀ s a, (p.label s).rule.unfolded = some a →
        a.size < ctx.binderFormula.size → (ctx.blocked a).isSome = true)
    (correct : ∀ old s, CorrectTest
        (if old then ctx.blocked else enlarge ctx.blocked ctx.binderFormula ctx.parameter)
        s (tests (old,s))) :
    (ctx.equations mask required solve).progress := by
  intro v b
  exact progress_all least smaller correct v b

end MuMALL.TransferArena.Context
