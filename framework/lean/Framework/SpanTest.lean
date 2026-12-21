import Framework.GluingFamily

/-! A multilinear closing test cannot be nonzero on the ordinary span if every independent choice of ordinary arguments gives zero. All sums here are finite. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Caps
open Spaces

variable {D B I A : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem expand {f : Table D B} (h : f ∈ on F B) :
    ∃ (U : Type) (_ : Fintype U) (c : U → ℂ) (G : U → Diagram F B),
      ∀ y, f y=∑ j, c j*(G j).eval y := by
  classical
  obtain ⟨t,k,s⟩ := Submodule.mem_span_finite_of_mem_span h
  have m (x : t) : ∃ G : Diagram F B, G.eval=x.val := k x.property
  choose G g using m
  have a : (t : Set (Table D B))=Set.range (fun x : t => (G x).eval) := by
    simp only [g]
    ext; simp
  rw [a] at s
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp s
  exact ⟨t,inferInstance,c,G,fun y => by simp [Finset.sum_apply]⟩

variable [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

def close (f : Table D ((I × B) ⊕ A)) (g : I → Table D B) : Table D A :=
  fun x => ∑ z : I × B → D, f (Sum.elim z x)*∏ i, g i (fun b => z (i,b))

theorem expansion (f : Table D ((I × B) ⊕ A)) (g : I → Table D B) (h : ∀ i, g i ∈ on F B) :
    ∃ (U : Type) (_ : Fintype U) (c : U → ℂ) (G : U → I → Diagram F B),
      ∀ x, close f g x=∑ j, c j*close f (fun i => (G j i).eval) x := by
  choose J a c G m using fun i => expand (h i)
  let _ := a
  refine ⟨(i : I) → J i,inferInstance,fun u => ∏ i, c i (u i),fun u i => G i (u i),fun x => ?_⟩
  simp only [close,m,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib,mul_left_comm]

end Holant.Framework.Caps
