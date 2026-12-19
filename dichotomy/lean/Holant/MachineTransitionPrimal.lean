import Holant.MachineTransitionDensity

/-! A pure visit can also be read from its local primal slice. Its
supported inverse is the unique solution of four bounded matrix equations.
The product branch needs only the two endpoint projectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle Chart

variable {A B K : Type} [Fintype A] [Field K]

def ketColumn (F : Matrix (A × A) B K) (b : B) : Matrix A A K :=
  Matrix.of fun i j => F (i,j) b

def Columns (F : Matrix (A × A) B K) (M : Matrix A A K) : Prop :=
  ∃ a : B → K, (∃ b, a b ≠ 0) ∧ ∀ b, ketColumn F b = a b • M

theorem pure_inverse_unique {P Q M N N' : Matrix A A K}
    (h : Transition.Pure P Q M N) (h' : Transition.Pure P Q M N') : N = N' := by
  rw [← h.onP',← h'.right,← Matrix.mul_assoc,h.left,h'.onQ]

theorem pure_scale {P Q M N : Matrix A A K} (h : Transition.Pure P Q M N) {c : K} (hc : c ≠ 0) :
    Transition.Pure P Q (c • M) (c⁻¹ • N) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul,h.right]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,h.left]
  · rw [Matrix.mul_smul,h.onP]
  · rw [Matrix.mul_smul,h.onQ]

omit [Fintype A] in
theorem conjugation_scale (M N : Matrix A A K) {c : K} (hc : c ≠ 0) :
    Transition.C (c • M) (c⁻¹ • N) = Transition.C M N := by
  ext i j
  change (c * M i.1 j.1) * (c⁻¹ * N j.2 i.2) = M i.1 j.1 * N j.2 i.2
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hc,one_mul]

theorem exists_ketColumn {P Q M N : Matrix A A K} {F : Matrix (A × A) B K}
    (hp : Transition.Support P) (h : Transition.Pure P Q M N) (hf : Columns F M) :
    ∃ b, ketColumn F b ≠ 0 := by
  obtain ⟨a,⟨b,hb⟩,ha⟩ := hf
  have hm : M ≠ 0 := fun e => hp.unit (by rw [← h.right,e,Matrix.zero_mul,Matrix.trace_zero])
  exact ⟨b,fun e => (smul_ne_zero hb hm) ((ha b).symm.trans e)⟩

theorem column_pure {P Q M N : Matrix A A K} {F : Matrix (A × A) B K} {b : B}
    (h : Transition.Pure P Q M N) (hf : Columns F M) (hb : ketColumn F b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ketColumn F b = c • M ∧
      Transition.Pure P Q (ketColumn F b) (c⁻¹ • N) ∧
      Transition.C (ketColumn F b) (c⁻¹ • N) = Transition.C M N := by
  obtain ⟨a,_,ha⟩ := hf
  have ha' : a b ≠ 0 := fun e => hb (by rw [ha,e,zero_smul])
  refine ⟨a b,ha',ha b,?_,?_⟩
  · rw [ha]
    exact pure_scale h ha'
  · rw [ha]
    exact conjugation_scale M N ha'

section Read
variable {X : Type} {enc : X → Word} {L : X → Type} {e : Index L} [∀ x, Field (L x)]
  (g : e.RingOps false (fun _ => True) enc)
  {P Q M N : ∀ x, Matrix A A (L x)} {F : ∀ x, Matrix (A × A) B (L x)}
include g

theorem pure_test (hp : MatRead enc e P) (hq : MatRead enc e Q)
    (hm : MatRead enc e M) (hn : MatRead enc e N) :
    Tests enc (fun x => Transition.Pure (P x) (Q x) (M x) (N x)) := by
  refine (((MatRead.mul g hm hn).eq hp).and (((MatRead.mul g hn hm).eq hq).and
    (((MatRead.mul g hp hm).eq hm).and ((MatRead.mul g hq hn).eq hn)))).iff ?_
  exact fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.right,h.left,h.onP,h.onQ⟩⟩

theorem pure_inverse_read (hp : MatRead enc e P) (hq : MatRead enc e Q) (hm : MatRead enc e M)
    (h : ∀ x, ∃ N, Transition.Pure (P x) (Q x) (M x) N) :
    ∃ N : ∀ x, Matrix A A (L x), MatRead enc e N ∧ ∀ x, Transition.Pure (P x) (Q x) (M x) (N x) := by
  apply MatRead.choose g (fun x N => Transition.Pure (P x) (Q x) (M x) N) _ h
  intro Y code r N hr hN
  exact pure_test (g.read r hr) (hp.read r hr) (hq.read r hr) (hm.read r hr) hN

omit [Fintype A] in
theorem pure_box_read (hm : MatRead enc e M) (hn : MatRead enc e N) :
    MatRead enc e (fun x => Transition.C (M x) (N x)) :=
  fun i j => g.mul (hm i.1 j.1) (hn j.2 i.2)

theorem product_box_read (hp : MatRead enc e P) (hq : MatRead enc e Q) :
    MatRead enc e (fun x => Transition.Z (P x) (Q x)) :=
  fun i j => g.mul (g.mul (hp i.1 i.2) (hq j.2 j.1)) (g.inv (MatRead.trace g hq))

theorem read_ketColumn [Fintype B] [Nonempty B] (hf : MatRead enc e F)
    (h : ∀ x, ∃ b, ketColumn (F x) b ≠ 0) :
    ∃ b : X → B, Known false (fun _ => True) enc b ∧
      (∀ x, ketColumn (F x) (b x) ≠ 0) ∧
      MatRead enc e (fun x => ketColumn (F x) (b x)) := by
  have col (b : B) : MatRead enc e (fun x => ketColumn (F x) b) := fun i j => hf (i,j) b
  obtain ⟨b,hb,hz⟩ := Known.witness (fun x j => ketColumn (F x) j ≠ 0)
    (fun j => ((col j).eq (MatRead.zero g A A)).not) h
  refine ⟨b,hb,hz,fun i j => ?_⟩
  exact hb.branch (fun c x => Encoding.unary (e.slot x (F x (i,j) c)).val) (fun c => hf (i,j) c)

/-- A numerically chosen column and its numerically solved inverse give
the exact visit box of the physical primal, with a projectively exact ket. -/
theorem read_pure_visit [Fintype B] [Nonempty B] (hf : MatRead enc e F)
    (hp : MatRead enc e P) (hq : MatRead enc e Q)
    (hP : ∀ x, Transition.Support (P x))
    (hPure : ∀ x, ∃ N, Transition.Pure (P x) (Q x) (M x) N)
    (hCols : ∀ x, Columns (F x) (M x)) :
    ∃ (M' N' : ∀ x, Matrix A A (L x)),
      MatRead enc e M' ∧ MatRead enc e N' ∧
      (∀ x, ∃ c : L x, c ≠ 0 ∧ M' x = c • M x) ∧
      (∀ x, Transition.Pure (P x) (Q x) (M' x) (N' x)) ∧
      ∀ N : ∀ x, Matrix A A (L x),
        (∀ x, Transition.Pure (P x) (Q x) (M x) (N x)) →
        ∀ x, Transition.C (M' x) (N' x) = Transition.C (M x) (N x) := by
  choose N hN using hPure
  obtain ⟨b,_,hb,hm⟩ := read_ketColumn g hf
    (fun x => exists_ketColumn (hP x) (hN x) (hCols x))
  let M' := fun x => ketColumn (F x) (b x)
  have cert (x : X) := column_pure (hN x) (hCols x) (hb x)
  obtain ⟨N',hn,hn'⟩ := pure_inverse_read g hp hq hm (M := M')
    (fun x => by obtain ⟨c,_,_,h,_⟩ := cert x; exact ⟨c⁻¹ • N x,h⟩)
  refine ⟨M',N',hm,hn,(fun x => ?_),hn',fun T hT x => ?_⟩
  · obtain ⟨c,hc,eq,_,_⟩ := cert x
    exact ⟨c,hc,eq⟩
  · obtain ⟨c,_,_,h,eq⟩ := cert x
    rw [pure_inverse_unique (hn' x) h,eq,pure_inverse_unique (hN x) (hT x)]

end Read
end Holant.Oracle.Transfer
