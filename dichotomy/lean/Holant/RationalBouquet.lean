import Holant.RationalSeparation
import Holant.ConnectedFinite
import Mathlib.Algebra.MvPolynomial.Monad

/-! The same finite integer equations apply to each four-port gadget.
Pullback along a gadget uses only integer polynomials. This keeps the
identity label fixed and the external arguments in their given order. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Directed
open MvPolynomial

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem bouquet_integer_equations (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    ∃ L : Finset (MvPolynomial (Port → D) ℤ), ∀ T : Four D, PassesBase T ↔
      ∀ f ∈ L, eval₂ (algebraMap ℤ ℂ) T f = 0 :=
  Interpolation.finite_integer_equations passes_hull (fun σ y => (passesBase_map σ y).mpr)

variable (F : Alphabet D)

private def weightsZ : (i : F.Label) → (Fin (F.degree i) → D) →
    MvPolynomial (FormatCoordinates F) ℤ
  | none,v => if v (0 : Fin 2) = v (1 : Fin 2) then 1 else 0
  | some i,v => X ⟨i,v⟩

omit [Fintype D] [Nonempty D] in
private theorem weightsZ_eval (x : FormatCoordinates F → ℂ) (i : F.Label)
    (a : Fin (F.degree i) → D) :
    eval₂Hom (algebraMap ℤ ℂ) x (weightsZ F i a) = formatWeight F x i a := by
  cases i with
  | none =>
    by_cases h : a (0 : Fin 2) = a (1 : Fin 2) <;> simp [weightsZ, formatWeight,h]
  | some i => simp [weightsZ, formatWeight]

def pull_test (G : Gadget F) (f : MvPolynomial (Port → D) ℤ) :
    MvPolynomial (FormatCoordinates F) ℤ :=
  bind₁ (G.graph.eval (weightsZ F)) f

omit [Nonempty D] in
theorem pull_test_eval (G : Gadget F) (f : MvPolynomial (Port → D) ℤ)
    (x : FormatCoordinates F → ℂ) :
    eval₂ (algebraMap ℤ ℂ) x (pull_test F G f) =
      eval₂ (algebraMap ℤ ℂ) (formatGadgetValue F G x) f := by
  have eq : (fun j => eval₂Hom (algebraMap ℤ ℂ) x (G.graph.eval (weightsZ F) j)) =
      formatGadgetValue F G x := by
    funext j
    simp only [formatGadgetValue,Wiring.eval,Wiring.term,map_sum,map_prod,weightsZ_eval]
  change eval₂Hom _ _ (bind₁ _ _) = _
  rw [eval₂Hom_bind₁,eq]
  rfl

/-- Each equation in the finite test retains its witness gadget. -/
theorem tagged_integer_tests :
    ∃ L : Finset (Gadget F × MvPolynomial (FormatCoordinates F) ℤ),
      ∀ (x : FormatCoordinates F → ℂ),
        ((∀ G, PassesBase (formatGadgetValue F G x)) ↔
          ∀ b ∈ L, eval₂ (algebraMap ℤ ℂ) x b.2 = 0) ∧
        (∀ b ∈ L, eval₂ (algebraMap ℤ ℂ) x b.2 ≠ 0 →
          ¬ PassesBase (formatGadgetValue F b.1 x)) := by
  classical
  obtain ⟨S,hS⟩ := finite_gadget_tests F
  obtain ⟨P,hP⟩ := bouquet_integer_equations D
  let tag := fun t : Gadget F × MvPolynomial (Port → D) ℤ => (t.1,pull_test F t.1 t.2)
  refine ⟨(S ×ˢ P).image tag,fun x => ?_⟩
  have test (b : Gadget F × MvPolynomial (FormatCoordinates F) ℤ) (hb : b ∈ (S ×ˢ P).image tag)
      (h : PassesBase (formatGadgetValue F b.1 x)) :
      eval₂ (algebraMap ℤ ℂ) x b.2 = 0 := by
    obtain ⟨⟨G,f⟩,hm,rfl⟩ := Finset.mem_image.mp hb
    rw [show (tag (G,f)).2 = pull_test F G f from rfl,pull_test_eval]
    exact (hP _).mp h f (Finset.mem_product.mp hm).2
  refine ⟨⟨fun h b hb => test b hb (h _),fun h => (hS x).mp ?_⟩,
    fun b hb hn hp => hn (test b hb hp)⟩
  intro G hG
  apply (hP _).mpr
  intro f hf
  rw [← pull_test_eval]
  exact h (tag (G,f)) (Finset.mem_image_of_mem tag (Finset.mem_product.mpr ⟨hG,hf⟩))

theorem format_integer_equations :
    ∃ L : Finset (MvPolynomial (FormatCoordinates F) ℤ),
      ∀ (x : FormatCoordinates F → ℂ) (hx : ∀ i, IsAlgebraic ℚ (x i)),
        Passes (Many.withEntries F x hx) ↔
          ∀ f ∈ L, eval₂ (algebraMap ℤ ℂ) x f = 0 := by
  classical
  obtain ⟨S,hS⟩ := tagged_integer_tests F
  refine ⟨S.image Prod.snd,fun x hx => ?_⟩
  have test : Passes (Many.withEntries F x hx) ↔ ∀ G, PassesBase (formatGadgetValue F G x) := by
    constructor
    · intro h G
      rw [← Many.refill_eval F x hx]
      exact h _
    · intro h G
      obtain ⟨g,rfl⟩ := Many.refill_surjective F x hx G
      rw [Many.refill_eval]
      exact h g
  rw [test,(hS x).1,Finset.forall_mem_image]

end Holant.Directed
