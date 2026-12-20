import Holant.RationalBouquet
import Holant.RecognitionPolynomial
import Holant.RecognitionPresentation
import Holant.MachineFiniteArray

/-! Recognition at fixed format, with a witness. The same machine works for
arbitrary dimensions of the coefficient field. Its input contains a dense
multiplication table, unit vector, common denominator and the coordinates.
The finite list of test gadgets depends on the format alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Holant.Oracle.Recognition
open _root_.Holant.Directed MvPolynomial
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D)

structure Input (F : Alphabet D) where
  table : Tables (FormatCoordinates F)
  basis : Fin table.n → ℂ
  val : FormatCoordinates F → ℂ
  correct : Presents table basis val

omit [Nonempty D] [DecidableEq D] in
theorem input_exists (x : FormatCoordinates F → ℂ) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ u : Input F, u.val = x := by
  obtain ⟨t,b,h⟩ := presentation x hx
  exact ⟨⟨t,b,x,h⟩,rfl⟩

variable {F}

def Input.language (a : Input F) := Many.withEntries F a.val a.correct.algebraic

def Input.word (a : Input F) : Word := a.table.word

def Input.gadget (a : Input F) (G : Gadget F) : Gadget a.language :=
  Many.refill F a.val a.correct.algebraic G

omit [Nonempty D] in
theorem Input.eval (a : Input F) (G : Gadget F) :
    (a.gadget G).eval = formatGadgetValue F G a.val := Many.refill_eval F _ _ _

omit [Nonempty D] in
theorem Input.pass (a : Input F) : Passes a.language ↔
    ∀ G : Gadget F, PassesBase (formatGadgetValue F G a.val) := by
  constructor
  · intro h G
    rw [← a.eval]
    exact h _
  · intro h G
    obtain ⟨g,rfl⟩ := Many.refill_surjective F a.val a.correct.algebraic G
    change PassesBase (a.gadget g).eval
    rw [a.eval]
    exact h g

private def miss {n : ℕ} (v : Fin n → Prop) : Option (Fin n) :=
  if h : ∃ i, ¬v i then some h.choose else none

private theorem miss_none {n : ℕ} (v : Fin n → Prop) : miss v = none ↔ ∀ i, v i := by
  unfold miss
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    exact ⟨fun e => (by cases e),fun yes => (hj (yes j)).elim⟩
  · rename_i h
    exact ⟨fun _ i => Classical.byContradiction (fun no => h ⟨i,no⟩),fun _ => rfl⟩

private theorem miss_some {n : ℕ} (v : Fin n → Prop) (i : Fin n)
    (h : miss v = some i) : ¬v i := by
  unfold miss at h
  split at h
  · rename_i ex
    cases Option.some.inj h
    exact ex.choose_spec
  · cases h

variable (F)

/-- A fixed-format branch decision. On failure the returned index names
a specific gadget of the original input alphabet. -/
theorem classify :
    ∃ (n : ℕ) (g : Fin n → Gadget F) (r : Input F → Option (Fin n)),
      Tests Input.word r ∧
      ∀ a, (r a = none ↔ Passes a.language) ∧
        ∀ i, r a = some i → ¬ PassesBase (a.gadget (g i)).eval := by
  obtain ⟨L,hL⟩ := tagged_integer_tests F
  let n := Fintype.card L
  let tag : Fin n ≃ L := (Fintype.equivFin L).symm
  let g (i : Fin n) := (tag i).val.1
  let v := fun (a : Input F) (i : Fin n) =>
    eval₂ (algebraMap ℤ ℂ) a.val (tag i).val.2 = 0
  have all : Tests Input.word v := by
    apply Known.tuple
    intro i
    exact test_equation (access (fun a : Input F => a.table)) (fun a => a.correct) (tag i).val.2
  refine ⟨n,g,fun a => miss (v a),all.map miss,fun a => ⟨?_,?_⟩⟩
  · rw [miss_none,a.pass,(hL a.val).1]
    refine ⟨fun hv f hf => ?_,fun h i => h _ (tag i).property⟩
    obtain ⟨i,hi⟩ := tag.surjective ⟨f,hf⟩
    have e := hv i
    unfold v at e
    rw [hi] at e
    exact e
  intro i hi
  rw [a.eval]
  exact (hL a.val).2 _ (tag i).property (miss_some (v a) i hi)

end Holant.Oracle.Recognition
