import Holant.MachineTransitionLaws
import Holant.MachineTransitionQuery
import Holant.MachineTraceRead
import Holant.MachineOptions

/-! The arithmetic visit transfer comes directly from the local two-port
density. A pure density and a product density require the same trace
normalization, after ordering the second index in the outgoing chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle
open scoped Kronecker

variable {A K : Type} [Fintype A] [Field K]

def reshuffle (R : MapOn A K) : MapOn A K :=
  Matrix.of fun x y => R (x.1,y.1) (x.2,y.2)

def pureDensity (M N : Matrix A A K) : MapOn A K :=
  Matrix.of fun x y => M x.1 x.2 * N y.2 y.1

def densityBox (P : Matrix A A K) (R : MapOn A K) : MapOn A K :=
  (P.trace / R.trace) • reshuffle R

theorem pureDensity_trace (M N : Matrix A A K) : (pureDensity M N).trace = (M * N).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,pureDensity,Matrix.of_apply,Fintype.sum_prod_type,Matrix.mul_apply]

theorem densityBox_pure {P Q M N : Matrix A A K} (h : Transition.Pure P Q M N)
    (hp : Transition.Support P) {c : K} (hc : c ≠ 0) :
    densityBox P (c • pureDensity M N) = Transition.C M N := by
  have e : P.trace / (c * P.trace) * c = 1 := by
    field_simp [hc,hp.unit]
  ext x y
  rw [densityBox,Matrix.trace_smul,pureDensity_trace,h.right,smul_eq_mul]
  change P.trace / (c * P.trace) * (c * (M x.1 y.1 * N y.2 x.2)) = _
  rw [← mul_assoc,e,one_mul]
  rfl

theorem densityBox_product {P Q : Matrix A A K}
    (hp : Transition.Support P) (hq : Transition.Support Q) {c : K} (hc : c ≠ 0) :
    densityBox P (c • (P ⊗ₖ Qᵀ)) = Transition.Z P Q := by
  have tr : (P ⊗ₖ Qᵀ).trace = P.trace * Q.trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.kronecker_apply,Matrix.transpose_apply,
      Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  have e : P.trace / (c * (P.trace * Q.trace)) * c = Q.trace⁻¹ := by
    field_simp [hc,hp.unit,hq.unit]
  ext x y
  rw [densityBox,Matrix.trace_smul,tr,smul_eq_mul]
  change P.trace / (c * (P.trace * Q.trace)) * (c * (P x.1 x.2 * Q y.2 y.1)) =
    P x.1 x.2 * Q y.2 y.1 * Q.trace⁻¹
  rw [← mul_assoc,e,mul_comm]

/-- One density normalization certifies the step on both branches. -/
theorem densityBox_step {P Q M : Matrix A A K} {R : MapOn A K} {pure : Prop}
    (hp : Transition.Support P) (hq : Transition.Support Q)
    (hPure : pure → ∃ (N : Matrix A A K) (c : K), c ≠ 0 ∧ Transition.Pure P Q M N ∧ R = c • pureDensity M N)
    (hProduct : ¬pure → ∃ c : K, c ≠ 0 ∧ R = c • (P ⊗ₖ Qᵀ)) :
    Transition.Step P Q M (densityBox P R) pure where
  start := hp
  finish := hq
  pure h := by
    obtain ⟨N,c,hc,hMN,rfl⟩ := hPure h
    exact ⟨N,hMN,densityBox_pure (c := c) hMN hp hc⟩
  product h := by
    obtain ⟨c,hc,rfl⟩ := hProduct h
    exact densityBox_product hp hq hc

/-- Read the primal from one row-column slice of the normalized transfer. -/
def pivotPrimal (T : MapOn A K) (row col : A × A) : Matrix A A K :=
  Matrix.of fun i j => T (i,row.2) (j,col.2)

/-- The other slice divided by the pivot is the corresponding partial inverse. -/
def pivotDual (T : MapOn A K) (row col : A × A) : Matrix A A K :=
  Matrix.of fun i j => T (row.1,j) (col.1,i) / T row col

omit [Fintype A] in
theorem pivot_factors {M N : Matrix A A K} {row col : A × A}
    (h : Transition.C M N row col ≠ 0) :
    ∃ a : K, a ≠ 0 ∧
      pivotPrimal (Transition.C M N) row col = a • M ∧
      pivotDual (Transition.C M N) row col = a⁻¹ • N := by
  let a := N col.2 row.2
  let b := M row.1 col.1
  change b * a ≠ 0 at h
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp h).2
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp h).1
  refine ⟨a,ha,?_,?_⟩
  · ext i j
    exact mul_comm _ _
  · ext i j
    change b * N i j / (b * a) = a⁻¹ * N i j
    field_simp [hb,ha]

theorem pivot_sound {P Q M N : Matrix A A K} {T : MapOn A K} {row col : A × A}
    (hMN : Transition.Pure P Q M N) (hT : T = Transition.C M N) (h : T row col ≠ 0) :
    Transition.Pure P Q (pivotPrimal T row col) (pivotDual T row col) ∧
      T = Transition.C (pivotPrimal T row col) (pivotDual T row col) ∧
      ∃ a : K, a ≠ 0 ∧ pivotPrimal T row col = a • M := by
  subst T
  obtain ⟨a,ha,hM,hN⟩ := pivot_factors h
  refine ⟨?_,?_,a,ha,hM⟩
  · rw [hM,hN]
    refine ⟨?_,?_,?_,?_⟩
    · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ ha,one_smul,hMN.right]
    · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ ha,one_smul,hMN.left]
    · rw [Matrix.mul_smul,hMN.onP]
    · rw [Matrix.mul_smul,hMN.onQ]
  · rw [hM,hN]
    ext i j
    change M i.1 j.1 * N j.2 i.2 = (a * M i.1 j.1) * (a⁻¹ * N j.2 i.2)
    rw [mul_mul_mul_comm,mul_inv_cancel₀ ha,one_mul]

theorem exists_pivot {P Q M N : Matrix A A K} (hP : Transition.Support P)
    (hMN : Transition.Pure P Q M N) : ∃ row col, Transition.C M N row col ≠ 0 := by
  by_contra! h
  have nz : P ≠ 0 := fun e => hP.unit (by rw [e,Matrix.trace_zero])
  have hM : M ≠ 0 := fun e => nz (by rw [← hMN.right,e,Matrix.zero_mul])
  have hN : N ≠ 0 := fun e => nz (by rw [← hMN.right,e,Matrix.mul_zero])
  apply hM
  ext i j
  by_contra ne
  apply hN
  ext k l
  exact (mul_eq_zero.mp (h (i,l) (j,k))).resolve_left ne

section Read
open Chart
variable {X : Type} {enc : X → Word} {L : X → Type} {e : Index L} [∀ x, Field (L x)]
  (g : e.RingOps false (fun _ => True) enc)
  {P : ∀ x, Matrix A A (L x)} {T R : ∀ x, MapOn A (L x)}
include g

theorem densityBox_read (hp : MatRead enc e P) (hr : MatRead enc e R) :
    MatRead enc e (fun x => densityBox (P x) (R x)) := by
  intro i j
  exact g.mul (g.div (MatRead.trace g hp) (MatRead.trace g hr)) (hr (i.1,j.1) (i.2,j.2))

omit [Fintype A] in
theorem pivot_read (hT : MatRead enc e T) (row col : A × A) :
    MatRead enc e (fun x => pivotPrimal (T x) row col) ∧
      MatRead enc e (fun x => pivotDual (T x) row col) :=
  ⟨fun i j => hT (i,row.2) (j,col.2),fun i j => g.div (hT (row.1,j) (col.1,i)) (hT row col)⟩

omit [Fintype A] in
theorem pivot_read_known (hT : MatRead enc e T) {p : X → (A × A) × (A × A)}
    (hp : Known false (fun _ => True) enc p) :
    MatRead enc e (fun x => pivotPrimal (T x) (p x).1 (p x).2) ∧
      MatRead enc e (fun x => pivotDual (T x) (p x).1 (p x).2) := by
  constructor
  · intro i j
    exact hp.branch (fun z x => Encoding.unary (e.slot x (pivotPrimal (T x) z.1 z.2 i j)).val)
      (fun z => (pivot_read g hT z.1 z.2).1 i j)
  · intro i j
    exact hp.branch (fun z x => Encoding.unary (e.slot x (pivotDual (T x) z.1 z.2 i j)).val)
      (fun z => (pivot_read g hT z.1 z.2).2 i j)

theorem read_nonzero_pivot [Nonempty A] (hT : MatRead enc e T)
    (h : ∀ x, ∃ row col, T x row col ≠ 0) :
    ∃ p : X → (A × A) × (A × A), Known false (fun _ => True) enc p ∧
      (∀ x, T x (p x).1 (p x).2 ≠ 0) ∧
      MatRead enc e (fun x => pivotPrimal (T x) (p x).1 (p x).2) ∧
      MatRead enc e (fun x => pivotDual (T x) (p x).1 (p x).2) := by
  obtain ⟨p,hp,hz⟩ := Known.witness (fun x (z : (A × A) × (A × A)) => T x z.1 z.2 ≠ 0)
    (fun z => ((hT z.1 z.2).eq g.zero).not)
    (fun x => by obtain ⟨row,col,hz⟩ := h x; exact ⟨(row,col),hz⟩)
  exact ⟨p,hp,hz,pivot_read_known g hT hp⟩

end Read

section Pack
open Chart
variable {X : Type} {enc : X → Word} {L : X → Type} {e : Index L} [∀ x, Field (L x)]
  {b d : ℕ} [NeZero d] {P : ∀ x, Matrix (Fin d) (Fin d) (L x)}
  {T R : ∀ x, Box d (L x)} {i j : X → Fin b}

omit [∀ x, Field (L x)] in
theorem box_tape (hT : MatRead enc e T) : Boxes enc e T := by
  change Tape enc (fun x => Tape.matrixCode (e.scalar x)) (fun x => flat (T x))
  apply Tape.matrix (.const _ _) (.const _ _)
  intro Y code r u v hr hu hv
  have : NeZero (d*d) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne d)⟩
  exact (hu.asFin.map₂ hv.asFin Prod.mk).branch
    (fun z y => Encoding.unary ((e.slot (r y)) (flat (T (r y)) z.1 z.2)).val)
    (fun z => (hT (finProdFinEquiv.symm z.1) (finProdFinEquiv.symm z.2)).read r hr)

omit [∀ x, Field (L x)] in
theorem key_tape (hi : Tape enc (fun _ => Tape.number) i)
    (hj : Tape enc (fun _ => Tape.number) j) (hT : MatRead enc e T) :
    Keys enc e (fun x => (i x,j x,T x)) :=
  hi.of_pair (hj.of_pair (box_tape hT))

theorem start_key_tape (hi : Tape enc (fun _ => Tape.number) i) (hP : MatRead enc e P)
    (g : e.RingOps false (fun _ => True) enc) :
    Keys enc e (fun x => (i x,i x,Transition.Y (P x))) :=
  key_tape hi hi (fun u v => g.mul (hP u.1 v.1) (hP v.2 u.2))

theorem density_key_tape (hi : Tape enc (fun _ => Tape.number) i)
    (hj : Tape enc (fun _ => Tape.number) j) (hP : MatRead enc e P) (hR : MatRead enc e R)
    (g : e.RingOps false (fun _ => True) enc) :
    Keys enc e (fun x => (i x,j x,densityBox (P x) (R x))) :=
  key_tape hi hj (densityBox_read g hP hR)

end Pack
end Holant.Oracle.Transfer
