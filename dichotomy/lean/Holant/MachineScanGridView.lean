import Holant.MachineScanPageReplay
import Holant.MachineWeylTensor

/-! A full vertex query uses the tensor product of the matrices in the
incident pages. These tensors transport in the product of the same frames. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Oracle.Chart.Transfer.BasisMap
open Matrix Channel Pauli
open scoped Classical Kronecker

variable {I K Ω : Type} [Fintype I] [DecidableEq I] [Field K] [Field Ω] {X Y : I → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
  {π : Descent.Place Ω} {ρ : K →+* Ω}

open Oracle.Chart.Weyl in
def product (a : ∀ i, BasisMap (X i) (Y i) Ω) : BasisMap (∀ i, X i) (∀ i, Y i) Ω where
  u := kron (fun i => (a i).u)
  v := kron (fun i => (a i).v)
  uv := by rw [kron_mul]; simp only [BasisMap.uv,kron_one]
  vu := by rw [kron_mul]; simp only [BasisMap.vu,kron_one]

open Oracle.Chart.Weyl in
theorem Holds.product {a : ∀ i, BasisMap (X i) (Y i) Ω}
    {M : ∀ i, Channel.Op (X i)} {N : ∀ i, Matrix (Y i) (Y i) K}
    (h : ∀ i, (a i).Holds π ρ (M i) (N i)) :
    (BasisMap.product a).Holds π ρ (kron M) (kron N) := by
  choose v u huv using h
  have hi (i : I) := u i
  choose L hL hR using hi
  let T : Matrix (∀ i, X i) (∀ i, X i) π.A := Matrix.of (fun x y => ∏ i, L i (x i) (y i))
  refine ⟨kron v,⟨T,?_,?_⟩,?_⟩
  · ext x y
    simp only [T,kron,Matrix.of_apply,Matrix.map_apply,map_prod]
    exact Finset.prod_congr rfl (fun i _ => congrFun (congrFun (hL i) (x i)) (y i))
  · ext x y
    simp only [T,kron,Matrix.of_apply,Matrix.map_apply,map_prod]
    exact Finset.prod_congr rfl (fun i _ => congrFun (congrFun (hR i) (x i)) (y i))
  · change (kron N).map ρ = kron (fun i => (a i).u) * kron v * kron (fun i => (a i).v)
    rw [kron_mul,kron_mul]
    ext x y
    simp only [kron,Matrix.of_apply,Matrix.map_apply,map_prod]
    exact Finset.prod_congr rfl (fun i _ => congrFun (congrFun (huv i) (x i)) (y i))

open Oracle.Chart.Weyl in
/-- The array ordering pairs the two copies of every physical incidence. -/
def vertexGate {K : Type} [Field K] (M : ∀ i, Matrix (Y i × Y i) (Y i × Y i) K) :
    Matrix ((∀ i, Y i) × (∀ i, Y i)) ((∀ i, Y i) × (∀ i, Y i)) K :=
  (kron M).submatrix (Assembly.zip Y Y) (Assembly.zip Y Y)

open Oracle.Chart.Weyl in
theorem Holds.vertexGate {a : ∀ i, BasisMap (X i) (Y i) Ω}
    {M : ∀ i, Channel.Op (X i × X i)} {N : ∀ i, Matrix (Y i × Y i) (Y i × Y i) K}
    (h : ∀ i, ((a i).pair (a i)).Holds π ρ (M i) (N i)) :
    ((BasisMap.product a).pair (BasisMap.product a)).Holds π ρ (vertexGate M) (vertexGate N) := by
  let s := Assembly.zip X X
  let t := Assembly.zip Y Y
  let b := BasisMap.product (X := fun i => X i × X i) (Y := fun i => Y i × Y i) (fun i => (a i).pair (a i))
  let f := (BasisMap.product a).pair (BasisMap.product a)
  have left : b.u.submatrix t s = f.u := by
    ext ⟨y₁,y₂⟩ ⟨x₁,x₂⟩
    change (∏ i, (a i).u (y₁ i) (x₁ i) * (a i).u (y₂ i) (x₂ i)) =
      (∏ i, (a i).u (y₁ i) (x₁ i)) * (∏ i, (a i).u (y₂ i) (x₂ i))
    exact Finset.prod_mul_distrib
  have right : b.v.submatrix s t = f.v := by
    ext ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
    change (∏ i, (a i).v (x₁ i) (y₁ i) * (a i).v (x₂ i) (y₂ i)) =
      (∏ i, (a i).v (x₁ i) (y₁ i)) * (∏ i, (a i).v (x₂ i) (y₂ i))
    exact Finset.prod_mul_distrib
  obtain ⟨Z,⟨L,hL,hZ⟩,hN⟩ := Holds.product h
  refine ⟨Z.submatrix s s,⟨L.submatrix s s,?_,?_⟩,?_⟩
  · exact congrArg (fun A : Matrix (∀ i, X i × X i) (∀ i, X i × X i) ℂ => A.submatrix s s) hL
  · exact congrArg (fun A : Matrix (∀ i, X i × X i) (∀ i, X i × X i) Ω => A.submatrix s s) hZ
  change ((kron N).map ρ).submatrix t t = f.u * Z.submatrix s s * f.v
  change (kron N).map ρ = b.u * Z * b.v at hN
  rw [hN,← left,← right,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

end Holant.Oracle.Chart.Transfer.BasisMap

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer
open Slot.Array
open scoped Classical

variable {C D W E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  [Fintype W] [Fintype E] [DecidableEq D] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : W → Type}
  [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)]
  {N : Sites S I (fun _ => D)} {π : Descent.Place Ω} {ρ : K →+* Ω}
  {n : ℕ} {U : N.Scan} {v : W}
  {a : I v → BasisMap D E Ω} {q : I v → Page n E K}

/-- The matrix assembled from page masks agrees with the full local grid
gate used in the characteristic-zero proof of the scan. -/
theorem grid_view (h : ∀ i, Depicts π ρ (a i) (U.slot ⟨v,i⟩) (q i))
    (m : Finset (Positions (U.selection.grids v))) (l : I v → List (Fin n))
    (nodup : ∀ i, (l i).Nodup)
    (keys : ∀ i, Depicts.portion (U.slot ⟨v,i⟩) (l i) = subset (U.selection.grids v) m i) :
    ((BasisMap.product a).pair (BasisMap.product a)).Holds π ρ
      ((grid (U.selection.grids v)).gate m) (BasisMap.vertexGate (fun i => (q i).mask (l i))) := by
  have masks (i : I v) : ((a i).pair (a i)).Holds π ρ
      ((U.selection.grids v i).gate (subset (U.selection.grids v) m i)) ((q i).mask (l i)) :=
    keys i ▸ (h i).mask (l i) (nodup i)
  exact (operator (U.selection.grids v) m).symm ▸ BasisMap.Holds.vertexGate masks

/-- Read the padded mask only on the requested incidence. The remaining
padding is handled by `Page.slot`. -/
def maskAddresses {b : ℕ} (T : Layout N b n) (m : Finset (Fin b × Fin n)) (i : I v) : List (Fin n) :=
  (List.finRange n).filter fun k => decide ((T.port v i,k) ∈ m)

omit [DecidableEq D] in
theorem mask_addresses_match {b : ℕ} (T : Layout N b n) (m : Finset (Fin b × Fin n)) (i : I v) :
    Depicts.portion (U.slot ⟨v,i⟩) (maskAddresses T m i) =
      subset (U.selection.grids v) (T.mask U v m) i := by
  ext j
  simp only [Depicts.in_portion,maskAddresses,List.mem_filter,List.mem_finRange,true_and,
    decide_eq_true_eq,subset,Layout.mask,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨k,h,hk⟩
    have eq : k = T.label U (p := ⟨v,i⟩) j := Fin.ext hk
    subst k
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  · intro h
    exact ⟨T.label U (p := ⟨v,i⟩) j,(Finset.mem_filter.mp h).2,rfl⟩

theorem padded_grid_view {b : ℕ} (T : Layout N b n) (m : Finset (Fin b × Fin n))
    (h : ∀ i, Depicts π ρ (a i) (U.slot ⟨v,i⟩) (q i)) :
    ((BasisMap.product a).pair (BasisMap.product a)).Holds π ρ
      ((grid (U.selection.grids v)).gate (T.mask U v m))
      (BasisMap.vertexGate (fun i => (q i).mask (maskAddresses T m i))) :=
  grid_view h _ _ (fun _ => (List.nodup_finRange _).filter _) (mask_addresses_match (U := U) T m)

end Holant.Pauli.Sites.Scan
