import Holant.ResidueIntrinsicMatching

/-! A line can be tested on the primal tensor. The identity on the
right is a transport by one operator on the second position and one
operator on the rest. The search uses neither the dual vector nor the
unknown Pauli basis. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix
open scoped Classical

variable {I J L k V : Type} [Field k] [Fintype I] [Fintype J] [Fintype L]
  [AddCommGroup V] [Module k V]
  {A : I → V} {B : J → L → V} {d : J → L → V →ₗ[k] k}


namespace Matching
variable (h : Matching A B d)

include h in
omit [Fintype I] in
theorem one_transport (i : I) (live : A i ≠ 0)
    (available : ∃ u : J → L → k,A i = ∑ j,∑ l,u j l • B j l) :
    ∃ j l, Related (k := k) (A i) (B j l) := by
  obtain ⟨u,r⟩ := available
  by_contra! no
  have zero (j : J) (l : L) : u j l = 0 := by
    rw [← h.coefficient u j l,← r]
    exact Classical.byContradiction fun e => no j l (h.follows i j l e)
  exact live (by rw [r]; simp [zero])

end Matching

variable {E F G : Type} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  [AddCommGroup G] [Module k G]

def Transported (P : E →ₗ[k] V) (Q : F →ₗ[k] G →ₗ[k] V) (a : E) : Prop :=
  a ≠ 0 ∧ ∃ (b : F) (c : G),P a = Q b c

theorem detect_line (P : E →ₗ[k] V) (Q : F →ₗ[k] G →ₗ[k] V)
    (u : I → E) (v : J → F) (w : L → G)
    (h : Matching (P ∘ u) (fun j l => Q (v j) (w l)) d)
    (fa : ∀ a,∃ f : I → k,a = ∑ i,f i • u i)
    (fb : ∀ b,∃ f : J → k,b = ∑ j,f j • v j)
    (fc : ∀ c,∃ f : L → k,c = ∑ l,f l • w l)
    (inj : Function.Injective P)
    {a : E} (t : Transported P Q a) :
    ∃ i, Related (k := k) a (u i) := by
  obtain ⟨ne,b,c,eq⟩ := t
  obtain ⟨r,er⟩ := fa a
  obtain ⟨s,es⟩ := fb b
  obtain ⟨t,et⟩ := fc c
  have pa : ∑ i,r i • (P ∘ u) i = P a := by rw [er,map_sum]; simp
  have test : ∑ i,r i • (P ∘ u) i = ∑ j,∑ l,(s j*t l) • Q (v j) (w l) := by
    rw [pa,eq,es,et]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have pos : ∑ i,r i • (P ∘ u) i ≠ 0 := by rw [pa]; exact fun e => ne (inj (e.trans (map_zero P).symm))
  obtain ⟨i,z,hz,line⟩ := h.detect test pos
  rw [pa] at line
  exact ⟨i,z,hz,inj (line.trans (map_smul P z (u i)).symm)⟩

omit [Fintype I] in
theorem all_lines (P : E →ₗ[k] V) (Q : F →ₗ[k] G →ₗ[k] V)
    (u : I → E) (v : J → F) (w : L → G)
    (h : Matching (P ∘ u) (fun j l => Q (v j) (w l)) d)
    (live : ∀ i,P (u i) ≠ 0)
    (span : ∀ i,∃ r : J → L → k,P (u i) = ∑ j,∑ l,r j l • Q (v j) (w l))
    {a : E} (line : ∃ i,Related (k := k) a (u i)) : Transported P Q a := by
  obtain ⟨i,c,hc,rfl⟩ := line
  obtain ⟨j,l,z,_,eq⟩ := h.one_transport i (live i) (span i)
  change P (u i) = z • Q (v j) (w l) at eq
  refine ⟨smul_ne_zero hc (fun e => live i (by rw [e,map_zero])),(c*z) • v j,w l,?_⟩
  rw [map_smul,eq,smul_smul,map_smul,LinearMap.smul_apply]

end Holant.Oracle.Chart.Intrinsic
