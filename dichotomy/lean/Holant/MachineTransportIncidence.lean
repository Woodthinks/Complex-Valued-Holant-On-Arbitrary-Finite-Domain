import Holant.MachineTransportCorner
import Holant.MachineTransportFrames

/-! Every component recovered from the intrinsic trace projector is on the
paired active support. The computed frames jointly resolve that support. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Pieces
open scoped Classical Kronecker

variable {A B C K I : Type} [Field K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [Fintype I] {L : I → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  {F : Matrix (A × B) C K} {G : Matrix C (A × B) K} {T P : Matrix A A K}
  {Q : Matrix (A × A) (A × A) K} {U : ∀ i, L i → L i → Matrix A A K} {m : I → ℕ}

/-- The identity amongst the reconstructed simple components is exactly
the active projector inferred from the input flattenings. -/
theorem Record.block_sum (r : Record F G T P Q) (hP : P * P = P)
    (hF : (P ⊗ₖ (1 : Matrix B B K)) * F = F) (h : Pieces U m)
    (expand : Pieces.normalized U m = Q) : ∑ i, block U i = P := by
  have hp : Supported F P P := ⟨hP,1,hF.trans (by rw [Matrix.one_kronecker_one,Matrix.one_mul])⟩
  have im : P ∈ Space (entries U) := by
    have hp' : readPair (Pieces.normalized U m) P = P := expand.symm ▸ r.identity hp
    exact ((h.projected P P).mpr hp'.symm).1
  have unit (D : Matrix A A K) (inSpan : D ∈ Space (entries U)) : (∑ i, block U i) * D = D := by
    unfold Space at inSpan
    induction inSpan using Submodule.span_induction with
    | mem D hd =>
      obtain ⟨⟨i,a,c⟩,rfl⟩ := hd
      rw [Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [block,entries,Matrix.sum_mul,h.unit,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      · intro j _ ne
        simp only [block,entries,Matrix.sum_mul,h.cross _ _ ne,Finset.sum_const_zero]
    | zero => simp
    | add D D' _ _ hd hd' => rw [Matrix.mul_add,hd,hd']
    | smul z D _ hd => rw [Matrix.mul_smul,hd]
  have each (i : I) (a b : L i) : U i a b * P = U i a b := by
    have e := restore h.pairing (marked (P := entries U) ⟨i,a,b⟩)
    rw [← as_kernel,expand] at e
    exact (e ▸ r.into (U i a b)).1
  have fixed : (∑ i, block U i) * P = ∑ i, block U i := by
    simp only [Matrix.sum_mul,block,each]
  exact fixed.symm.trans (unit P im)

end Holant.Oracle.Chart.Transfer

namespace Holant.Oracle.Chart.Pieces.Located
open Matrix Pieces Transfer
open scoped Classical Kronecker

variable {X A B C : Type} {K L : X → Type} [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  {enc : X → Word} {f : Index L} {d : ℕ}
  {F : ∀ x, Matrix (A × B) C (K x)} {G : ∀ x, Matrix C (A × B) (K x)}
  {P T : ∀ x, Matrix A A (K x)} {Q : ∀ x, Matrix (A × A) (A × A) (K x)}
  {s : Located enc f (fun x => (Q x).map (algebraMap (K x) (L x))) d}

theorem TensorFrames.cover_active (c : s.TensorFrames)
    (r : ∀ x, Record (F x) (G x) (T x) (P x) (Q x))
    (hP : ∀ x, P x * P x = P x) (hF : ∀ x, (P x ⊗ₖ (1 : Matrix B B (K x))) * F x = F x)
    (j : Shape d) (x : s.stratum j) :
    ∑ i, c.left j i x * c.right j i x = (P x.val).map (algebraMap (K x.val) (L x.val)) := by
  let θ := algebraMap (K x.val) (L x.val)
  have hp' : (P x.val).map θ * (P x.val).map θ = (P x.val).map θ := by
    rw [← Matrix.map_mul,hP]
  have hf' : ((P x.val).map θ ⊗ₖ (1 : Matrix B B (L x.val))) * (F x.val).map θ = (F x.val).map θ := by
    rw [← Matrix.map_one θ (map_zero θ) (map_one θ),← pair_map,← Matrix.map_mul,hF]
  simp only [fun i => (c.frame j i x).project]
  exact ((r x.val).map_corner θ).block_sum hp' hf' (s.ready j x).1 (s.ready j x).2

abbrev Carrier (j : Shape d) := Σ i : j.Block, j.Axis i × Fin (j.multiplicity i)

def TensorFrames.include (c : s.TensorFrames) (j : Shape d) (x : s.stratum j) :
    Matrix A (Carrier j) (L x.val) := Matrix.of fun a t => c.left j t.1 x a t.2

def TensorFrames.coordinates (c : s.TensorFrames) (j : Shape d) (x : s.stratum j) :
    Matrix (Carrier j) A (L x.val) := Matrix.of fun t a => c.right j t.1 x t.2 a

omit [DecidableEq A] in
theorem TensorFrames.include_mul_coordinates (c : s.TensorFrames) (j : Shape d) (x : s.stratum j) :
    c.include j x * c.coordinates j x = ∑ i, c.left j i x * c.right j i x := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_sigma,TensorFrames.include,TensorFrames.coordinates,
    Matrix.of_apply]

omit [DecidableEq A] in
theorem TensorFrames.coordinates_mul_include (c : s.TensorFrames) (j : Shape d) (x : s.stratum j) :
    c.coordinates j x * c.include j x = 1 := by
  have hm (i k : j.Block) (ne : i ≠ k) : c.right j i x * c.left j k x = 0 := by
    have h := (s.ready j x).1
    have p : block (s.table j x) i * block (s.table j x) k = 0 := by
      simp only [block,Matrix.mul_sum,Matrix.sum_mul,h.cross _ _ ne,Finset.sum_const_zero]
    have hi := (c.frame j i x).inverse
    have hk := (c.frame j k x).inverse
    have vi : c.right j i x * block (s.table j x) i = c.right j i x := by
      rw [← (c.frame j i x).project,← Matrix.mul_assoc,hi,Matrix.one_mul]
    have uk : block (s.table j x) k * c.left j k x = c.left j k x := by
      rw [← (c.frame j k x).project,Matrix.mul_assoc,hk,Matrix.mul_one]
    calc
      c.right j i x * c.left j k x = (c.right j i x * block (s.table j x) i) *
          (block (s.table j x) k * c.left j k x) := by rw [vi,uk]
      _ = c.right j i x * (block (s.table j x) i * block (s.table j x) k) * c.left j k x := by
         simp only [Matrix.mul_assoc]
      _ = 0 := by rw [p,Matrix.mul_zero,Matrix.zero_mul]
  ext ⟨i,a⟩ ⟨k,b⟩
  change (c.right j i x * c.left j k x) a b = (1 : Matrix (Carrier j) (Carrier j) (L x.val)) ⟨i,a⟩ ⟨k,b⟩
  by_cases he : i = k
  · subst k
    rw [(c.frame j i x).inverse]
    simp [Matrix.one_apply]
  · rw [hm i k he]
    simp [he]

theorem TensorFrames.paired_active (c : s.TensorFrames)
    (r : ∀ x, Record (F x) (G x) (T x) (P x) (Q x))
    (hP : ∀ x, P x * P x = P x) (hF : ∀ x, (P x ⊗ₖ (1 : Matrix B B (K x))) * F x = F x)
    (j : Shape d) (x : s.stratum j) :
    c.include j x * c.coordinates j x = (P x.val).map (algebraMap (K x.val) (L x.val)) ∧
      c.coordinates j x * c.include j x = 1 := by
  refine ⟨(c.include_mul_coordinates j x).trans (c.cover_active r hP hF j x),
    c.coordinates_mul_include j x⟩

end Holant.Oracle.Chart.Pieces.Located

namespace Holant.Oracle.Chart.Transfer
open Matrix Pieces
open scoped Classical Kronecker

variable {X A B C : Type} {K L : X → Type}
  [∀ x, Field (K x)] [∀ x, Fintype (K x)] [∀ x, Field (L x)] [∀ x, Fintype (L x)]
  [∀ x, Algebra (K x) (L x)] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  {enc : X → Word} {e : Index K} {f : Index L}
  {F : ∀ x, Matrix (A × B) C (K x)} {G : ∀ x, Matrix C (A × B) (K x)}
  {P T : ∀ x, Matrix A A (K x)} {Q : ∀ x, Matrix (A × A) (A × A) (K x)}

/-- From the original primal and active projection, compute an incidence
frame in the bounded search field. Its dual is the same frame with the
roles of inverse and inclusion transposed. -/
theorem Record.recover_frames (r : ∀ x, Record (F x) (G x) (T x) (P x) (Q x))
    (hP : ∀ x, P x * P x = P x) (hF : ∀ x, (P x ⊗ₖ (1 : Matrix B B (K x))) * F x = F x)
    (g : Extension.Indexed enc e f) (primal : MatRead enc e F) (active : MatRead enc e P)
    (p : X → ℕ) [∀ x, CharP (L x) (p x)] (hp : ∀ x, Fintype.card A < p x)
    (hdeg : ∀ x, ((Fintype.card A)^2).factorial ∣ Module.finrank (K x) (L x)) :
    ∃ (s : Located enc f (fun x => (Q x).map (algebraMap (K x) (L x))) (Fintype.card A))
      (c : s.TensorFrames), ∀ j (x : s.stratum j),
      c.include j x * c.coordinates j x = (P x.val).map (algebraMap (K x.val) (L x.val)) ∧
      c.coordinates j x * c.include j x = 1 ∧
      (c.coordinates j x)ᵀ * (c.include j x)ᵀ = ((P x.val).map (algebraMap (K x.val) (L x.val)))ᵀ ∧
      (c.include j x)ᵀ * (c.coordinates j x)ᵀ = 1 := by
  obtain ⟨s⟩ := Record.search_on_active r hP hF g primal active le_rfl hdeg (fun x n npos hn => by
    intro hz
    exact (not_le_of_gt (hn.trans_lt (hp x)))
      (Nat.le_of_dvd npos ((CharP.cast_eq_zero_iff (L x) (p x) n).mp hz)))
  obtain ⟨c⟩ := s.search_frames g.field rfl p hp
  refine ⟨s,c,fun j x => ?_⟩
  obtain ⟨uv,vu⟩ := c.paired_active r hP hF j x
  exact ⟨uv,vu,by rw [← Matrix.transpose_mul,uv],by rw [← Matrix.transpose_mul,vu,Matrix.transpose_one]⟩

end Holant.Oracle.Chart.Transfer
