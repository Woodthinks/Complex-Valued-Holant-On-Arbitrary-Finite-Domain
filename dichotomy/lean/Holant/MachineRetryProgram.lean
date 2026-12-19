import Holant.MachineRetry
import Holant.MachineStageProgram
import Holant.MachineWidth

/-! From logged feedback on failed stages to the bounded pinning solver. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum Stage

abbrev Schema.journal (S : Schema) := Tape.array (Tape.pair unary S.row)

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} {n : X → ℕ}
variable {E : X → Type} {e : ∀ x, E x → Word} {Q : ∀ x, Learning.Oracle (E x) (S x).D}
variable {gs : ∀ x, List (Learning.Gate (S x).D)} {s : ∀ x, Log (S x).D}
variable {p : ∀ x, Pins (S x).D}

theorem Tape.saved (hs : Tape enc (fun x => (S x).journal) s) :
    SampleAccess enc S (fun x => Stage.saved (s x)) := by
  intro Y code r k hr hk
  apply (hs.read r hr).filterMap
  intro Z src q v hq hv
  exact Tape.choose ((show Counts src _ from hv.fst).eq (hk.read q hq)) hv.snd.some (.none _ _)

def decodeSum {A B : Type} : A ⊕ B → Except A B
  | .inl e => .error e
  | .inr v => .ok v

theorem Tape.receive {u : ∀ x, Except (Learning.Message (E x) (S x).D) (Option (Row (S x).D))}
    (hs : Tape enc (fun x => (S x).journal) s) (hn : Counts enc n)
    (hu : Tape enc (fun x => err ((S x).message (e x)) (opt (S x).row)) u) :
    Tape enc (fun x => err (err (e x) (opt (S x).row)) (S x).journal)
      (fun x => Stage.receive (n x) (s x) (u x)) := by
  apply hu.splitExcept
  · intro Y code r v hr hv he
    have b : Tape code (fun y => err (e (r y)) (pair unary (S (r y)).row))
        (fun y => decodeSum (v y)) :=
      hv.cast (fun y => by cases v y <;> rfl)
    apply b.splitExcept
    · intro Z src q w hq hw he'
      exact ((hw.error (fun z => opt (S (r (q z))).row)).error _).cong (fun z => by
        rw [he]
        have eq := he' z
        cases hz : v (q z) <;> simp [hz,decodeSum] at eq
        rw [eq]
        rfl)
    · intro Z src q w hq hw he'
      have f := hr.read q hq
      have a := hs.read (r ∘ q) f
      have j : Counts src (fun z => (w z).1) := hw.fst
      have g := Tape.choose (j.lt (hn.read _ f)) (hw.cons a) a
      exact (g.ok _).cong (fun z => by
        rw [he]
        have eq := he' z
        cases hz : v (q z) <;> simp [hz,decodeSum] at eq
        rw [eq]
        rfl)
  · intro Y code r v _ hv he
    exact ((hv.ok (fun y => e (r y))).error _).cong (fun y => by rw [he]; rfl)

namespace Callable
variable (a : Callable enc S e Q) (g : GateList enc S gs) (h : Catalogued enc S d)
variable {lower : Learning.Solver} (hl : Programmable lower)
include a g h hl

theorem retry (hp : Tape enc (fun x => (S x).pins) p) (hn : Counts enc n) :
    Tape enc (fun x => Tape.err (e x) (Tape.opt (S x).row))
      (fun x => Learning.retry lower (S x).L (Q x) (gs x) (p x) (n x) (fun _ => [])) := by
  simp only [← Stage.retry_exact]
  refine Tape.loop (a := fun x => Tape.pair unary (S x).row |> Tape.array)
    (fun x => Stage.turn lower (S x).L (Q x) (gs x) (p x)) hn (Tape.nil _ _)
    ((Tape.none _ _).ok _) ?_ (hn.size.array (g.count.size.field h.span)) ?_
  · intro Y code r v hr hv
    have z := g.read r hr
    exact hv.receive z.count ((a.read r hr).attempt z (h.read _ hr) hl
      (s := fun y => Stage.saved (v y)) hv.saved (hp.read _ hr))
  · intro x k hk w hw
    obtain ⟨hlen,hm⟩ := Stage.run_size _ _ _ _ _ hw
    apply Tape.array_bound _ _ (hlen.trans hk)
    intro z hz
    rw [Tape.pair,push_length,unary,List.length_replicate,fieldSize]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hm _ hz).le) _)
      ((S x).row_bound (h.narrow x) _)

theorem solveStages : Callable enc S e
    (fun x => Learning.solveStages lower (S x).L (Q x) (gs x)) where
  test := by
    intro Y code r v hr hv
    have b := a.running g g.count r v hr hv
    exact b.cong (fun y => by simp [runningTest,Learning.solveStages])
  ask := by
    intro Y code r p hr hp
    have z := g.read r hr
    have b := h.read r hr
    exact (a.read r hr).retry z b hl hp (b.allowance z.count)

end Callable
end Holant.Oracle
