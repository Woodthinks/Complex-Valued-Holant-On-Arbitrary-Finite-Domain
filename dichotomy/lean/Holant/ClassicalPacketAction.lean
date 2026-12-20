import Holant.MachineFuseView
import Holant.ClassicalGridTerminal
import Holant.ClassicalArrayTable

/-! Compression of a list of packet actions into the tensor chart.
Every physical axis occurs once. A padding position acts as the
identity inside the selected block. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli.Slot
open Matrix Channel Change
open scoped Classical

namespace Grid

variable {D J K : Type} [Fintype D] [DecidableEq D] [DecidableEq K]
  {E : J → Op D} (L : Grid E) (a : J) (index : L.I ↪ K)
  (M : ∀ i,Op (L.T a i)) (A : K → Op D)

theorem position_product (full : ∀ i,A (index i) = Slot.action (L.position i a) (M i))
    (pad : ∀ k,k ∉ Set.range index → A k = E a)
    (ts : List K) (all : ∀ k,k ∈ ts) (once : ts.Nodup) (ne : ts ≠ []) :
    (ts.map A).prod = expand (L.V a) (kron M) := by
  let axes (s : List K) := Finset.univ.filter (fun i => index i ∈ s)
  have single (k : K) : A k = expand (L.V a) (kron (select M (axes [k]))) := by
    by_cases h : k ∈ Set.range index
    · obtain ⟨i,rfl⟩ := h
      have eq : axes [index i] = {i} := by ext; simp [axes,index.injective.eq_iff]
      rw [eq,full]
      exact Hilbert.one_action (L.V a) M i
    · have eq : select M (axes [k]) = fun _ => 1 := by
        funext i
        have diff : index i ≠ k := fun eq => h ⟨i,eq⟩
        simp [select,axes,diff]
      rw [pad k h,eq,kron_one,expand,Matrix.mul_one,L.supp]
  have part (s : List K) (good : s.Nodup) (live : s ≠ []) :
      (s.map A).prod = expand (L.V a) (kron (select M (axes s))) := by
    induction s with
    | nil => contradiction
    | cons k s ih =>
      by_cases empty : s = []
      · subst s
        simpa using single k
      obtain ⟨missing,ok⟩ := List.nodup_cons.mp good
      rw [List.map_cons,List.prod_cons,ih ok empty,single,expand_mul (L.iso a),kron_mul]
      refine congrArg (expand (L.V a)) (congrArg kron ?_)
      funext i
      by_cases same : index i = k
      · simp [select,axes,same,missing]
      · simp [select,axes,same]
  have whole : select M (axes ts) = M := by
    funext i
    simp [select,axes,all]
  rw [part ts once ne,whole]

end Grid

namespace Array

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t,Fintype (B t)] {E : ∀ t,J t → Op (B t)} (L : ∀ t,Grid (E t))
  (a : Config J) (M : ∀ i,Op (Row L a i))

theorem expand_kron :
    expand (chart L a) (kron M) =
      kron fun i => expand ((L i).V (a i)) (kron fun j => M ⟨i,j⟩) := by
  have eq : kron M =
      (kron (X := Grouped L a) (Y := Grouped L a) (fun t =>
        kron fun i => M ⟨t,i⟩)).submatrix (group L a) (group L a) := by
    ext x y
    simp only [kron,Matrix.of_apply,Matrix.submatrix_apply,Positions,Fintype.prod_sigma]
    rfl
  rw [chart,eq,expand,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,kron_star,kron_mul,kron_mul]
  rfl

end Array
end Holant.Pauli.Slot
