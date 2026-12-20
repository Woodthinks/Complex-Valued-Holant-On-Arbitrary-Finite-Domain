import Holant.ConnectedEquations
import Holant.RationalBouquet
import Holant.SpecializationFixed

/-! The same finite list of connected bases works before imposing
algebraicity of the entries. A simultaneous algebraic specialization
preserves the truth and falsity of every test in a fixed finite list. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open _root_.Holant.Directed Specialization Filter MvPolynomial

private theorem finite_agreement {A : Type} (L : Finset A)
    {P : Index → A → Prop} {Q : A → Prop}
    (h : ∀ a ∈ L, ∀ᶠ k in along, P k a ↔ Q a) :
    ∀ᶠ k in along, (∀ a ∈ L, P k a) ↔ ∀ a ∈ L, Q a := by
  have e : ∀ᶠ k in along, ∀ a ∈ L, P k a ↔ Q a := by
    rw [eventually_all_finset]
    exact h
  exact e.mono fun k hk => ⟨fun hp a ha => (hk a ha).mp (hp a ha),
    fun hq a ha => (hk a ha).mpr (hq a ha)⟩

private theorem polynomial_agreement {I : Type} (x : I → ℂ) (p : MvPolynomial I ℤ) :
    ∀ᶠ k in along, eval₂ (algebraMap ℤ ℂ) (sub k ∘ x) p = 0 ↔
      eval₂ (algebraMap ℤ ℂ) x p = 0 := by
  have t : Tracks (eval₂ (algebraMap ℤ ℂ) x p)
      (fun k => eval₂ (algebraMap ℤ ℂ) (sub k ∘ x) p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [eval₂_C]
      exact sub_int a
    | add p q hp hq =>
      simp only [eval₂_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [eval₂_mul,eval₂_X]
      exact hp.mul (Tracks.own _)
  by_cases h : eval₂ (algebraMap ℤ ℂ) x p = 0
  · filter_upwards [t,sub_zero] with k ht hz
    rw [← ht,h,hz]
  · filter_upwards [t,sub_ne h] with k ht hn
    exact iff_of_false (ht ▸ hn) h

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D)

private theorem base_agreement (x : FormatCoordinates F → ℂ) (H : Instance F) :
    ∀ᶠ k in along, PackedMatched (formatNetwork H (sub k ∘ x)) ↔
      PackedMatched (formatNetwork H x) := by
  obtain ⟨L,hL⟩ := connected_integer_equations H
  simp only [hL]
  exact finite_agreement L fun p _ => polynomial_agreement x p

private theorem bouquet_agreement (x : FormatCoordinates F → ℂ) :
    ∀ᶠ k in along, (∀ G, PassesBase (formatGadgetValue F G (sub k ∘ x))) ↔
      ∀ G, PassesBase (formatGadgetValue F G x) := by
  obtain ⟨L,hL⟩ := tagged_integer_tests F
  simp only [(hL _).1]
  exact finite_agreement L fun t _ => polynomial_agreement x t.2

omit [Nonempty D] in
private theorem refill_bouquets (x : FormatCoordinates F → ℂ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    (∀ G, PassesBase (formatGadgetValue F G x)) ↔ Passes (withEntries F x hx) := by
  constructor
  · intro h G
    obtain ⟨g,rfl⟩ := refill_surjective F x hx G
    rw [refill_eval]
    exact h g
  intro h g
  rw [← refill_eval F x hx]
  exact h _

private theorem refill_matched (x : FormatCoordinates F → ℂ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) (H : Instance F) :
    PackedMatched (formatNetwork H x) ↔
      ∀ R : Representative (refill F x hx H), R.val ≠ 0 → R.Matched := by
  rw [← packedMatched_iff_representative,network_refill H x hx]
  exact Iff.rfl

/-- For arbitrary complex entries, a finite list of connected bases
recognizes the four-port condition. -/
theorem finite_connected_four_tests_complex :
    ∃ S : Finset (Instance F), (∀ H ∈ S, Connected H ∧ 0 < H.edges) ∧
      ∀ x : FormatCoordinates F → ℂ, (∀ G, PassesBase (formatGadgetValue F G x)) ↔
        ∀ H ∈ S, PackedMatched (formatNetwork H x) := by
  obtain ⟨S,hS,tests⟩ := finite_connected_tests F
  refine ⟨S,hS,fun x => ?_⟩
  have e : ∀ᶠ k in along, (∀ H ∈ S, PackedMatched (formatNetwork H (sub k ∘ x))) ↔
      ∀ H ∈ S, PackedMatched (formatNetwork H x) :=
    finite_agreement S fun H _ => base_agreement F x H
  obtain ⟨k,hg,hb⟩ := ((bouquet_agreement F x).and e).exists
  have hx : ∀ i, IsAlgebraic ℚ ((sub k ∘ x) i) := fun _ => algebraic _ _
  rw [← hg,← hb,refill_bouquets F _ hx,tests _ hx]
  exact forall_congr' fun H => forall_congr' fun _ => (refill_matched F _ hx H).symm

theorem directed_iff_packed_complex (x : FormatCoordinates F → ℂ) :
    (∀ G, PassesBase (formatGadgetValue F G x)) ↔
      ∀ H : Instance F, PackedMatched (formatNetwork H x) := by
  constructor
  · intro h H
    obtain ⟨k,hg,hb⟩ := ((bouquet_agreement F x).and (base_agreement F x H)).exists
    have hx : ∀ i, IsAlgebraic ℚ ((sub k ∘ x) i) := fun _ => algebraic _ _
    exact hb.mp ((refill_matched F _ hx H).mpr
      (directed_iff_matched.mp ((refill_bouquets F _ hx).mp (hg.mpr h)) _))
  intro h
  obtain ⟨S,_,tests⟩ := finite_connected_four_tests_complex F
  exact (tests x).mpr fun H _ => h H

theorem directed_iff_connected_complex (x : FormatCoordinates F → ℂ) :
    (∀ G, PassesBase (formatGadgetValue F G x)) ↔
      ∀ H : Instance F, Connected H → 0 < H.edges → PackedMatched (formatNetwork H x) := by
  refine ⟨fun h H _ _ => (directed_iff_packed_complex F x).mp h H,fun h => ?_⟩
  obtain ⟨S,hS,tests⟩ := finite_connected_four_tests_complex F
  exact (tests x).mpr fun H hH => h H (hS H hH).1 (hS H hH).2

/-- At a fixed format, testing finitely many connected bases suffices
for every base, including disconnected and edgeless ones. -/
theorem finite_connected_tests_complex :
    ∃ S : Finset (Instance F), (∀ H ∈ S, Connected H ∧ 0 < H.edges) ∧
      ∀ x : FormatCoordinates F → ℂ, (∀ H ∈ S, PackedMatched (formatNetwork H x)) ↔
        ∀ H : Instance F, PackedMatched (formatNetwork H x) := by
  obtain ⟨S,hS,tests⟩ := finite_connected_four_tests_complex F
  exact ⟨S,hS,fun x => (tests x).symm.trans (directed_iff_packed_complex F x)⟩

end Holant.Many
