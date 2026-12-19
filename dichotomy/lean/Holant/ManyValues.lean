import Holant.ManyCone
import Holant.FiniteCovers

/-!
# All covers of one finite graph

A base has one edge for each color. On a cover, each color has its own
permutation of the sheets. The same action is used at every sheet.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Invariant
open Gauge (Rot)

structure Sheets (C : Type) where
  n : ℕ
  wire : C → Equiv.Perm (Fin n)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {T U : Op C D}

def Sheets.value (b : Sheets C) (T : Op C D) := close b.wire (fun _ => T)

theorem value_formula (b : Sheets C) (T : Op C D) :
    b.value T = ∑ x : Fin b.n → C → D, ∏ i, T (x i) (fun c => x (b.wire c i) c) := rfl

theorem value_cont (b : Sheets C) :
    Continuous (b.value (D := D)) := by
  rw [funext (value_formula b (D := D))]
  exact continuous_finsetSum _ fun x _ => continuous_finsetProd _ fun i _ =>
    continuous_id'.matrix_elem _ _

theorem finite_covers (C D : Type) [Fintype C] [DecidableEq C] [Fintype D] :
    ∃ s : Finset (Sheets C), ∀ T U : Op C D,
      (∀ b : Sheets C, b.value T = b.value U) ↔ ∀ b ∈ s, b.value T = b.value U := by
  let v := fun (b : Sheets C) (a : Bool) =>
    ∑ x : Fin b.n → C → D, ∏ i, MvPolynomial.X (a,x i,fun c => x (b.wire c i) c)
      (R := ℂ)
  obtain ⟨s,h⟩ := Holant.Directed.finite_zero_subfamily (fun b => v b false - v b true)
  refine ⟨s,fun T U => ?_⟩
  let p : Bool × Entry C D → ℂ := fun i => if i.1 then U i.2.1 i.2.2 else T i.2.1 i.2.2
  simpa [v,p,map_sum,map_prod,value_formula,sub_eq_zero] using h (MvPolynomial.eval p)

variable [DecidableEq D]

theorem value_act (g : Group C D) (b : Sheets C) (T : Op C D) :
    b.value (act g T) = b.value T := by
  let W := power (Fin b.n) (fun a => (g a).val)
  let V := power (Fin b.n) (fun a => (g a).inv)
  have hv : V * W = 1 := by
    change stack (fun _ : Fin b.n => (total g).inv) * stack (fun _ => (total g).val) = _
    rw [← stack_mul]
    simp only [Units.inv_val,stack_one]
  have he : W * sheet D b.wire⁻¹ = sheet D b.wire⁻¹ * W := power_commutes_sheet _ _
  unfold Sheets.value close
  rw [← trace_sheet, ← trace_sheet]
  have ha : stack (fun _ : Fin b.n => act g T) =
      W * stack (fun _ : Fin b.n => T) * V := by
    simp only [act,stack_mul]
    rfl
  rw [ha,Matrix.trace_mul_cycle,← mul_assoc,← he,Matrix.trace_mul_comm,
    ← mul_assoc,← mul_assoc,hv,one_mul,Matrix.trace_mul_comm]

theorem closure_value (h : U ∈ closure (orbit T)) (b : Sheets C) : b.value U = b.value T := by
  apply closure_minimal _ (isClosed_eq (value_cont b) continuous_const) h
  rintro _ ⟨u,rfl⟩
  exact value_act u b T

theorem recover (ht : Balanced T) (h : normSq U ≤ normSq T)
    (e : ∀ b : Sheets C, b.value T = b.value U) :
    ∃ u, turn u U = T := by
  let : CompactSpace (Rot D) := Gauge.compact_rot
  let : MeasurableSpace (Compact C D) := borel _
  let : BorelSpace (Compact C D) := ⟨rfl⟩
  let μ := (MeasureTheory.Measure.haar : MeasureTheory.Measure (Compact C D))
  apply moments_recover (μ := μ) ht h
  intro n
  have m := averaged_eq μ (fun _ : Fin n => T) (fun _ : Fin n => U) (fun σ => e ⟨n,σ⟩)
  have a := integrated_overlap μ (fun _ : Fin n => T) (fun _ => T)
  have b := integrated_overlap μ (fun _ : Fin n => T) (fun _ => U)
  rw [m] at a
  simpa only [Moments.moment,mul_one,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    using a.trans b.symm

theorem turn_in_closure (h : U ∈ closure (orbit T)) (u : Compact C D) :
    turn u U ∈ closure (orbit T) := by
  let g : Group C D := fun i => ⟨(u i).val,star (u i).val,(u i).property.2,(u i).property.1⟩
  exact translate h g

theorem covers_separate (ht : Balanced T) (hu : Balanced U)
    (e : ∀ b : Sheets C, b.value T = b.value U) : ∃ u, turn u T = U := by
  rcases le_total (normSq T) (normSq U) with h|h
  · exact recover hu h fun b => (e b).symm
  obtain ⟨u,he⟩ := recover ht h e
  exact ⟨u⁻¹,by rw [← he,turn_inv]⟩

end Holant.Many
