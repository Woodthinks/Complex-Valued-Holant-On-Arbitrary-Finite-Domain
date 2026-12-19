import Holant.MachineTransitionPrimal
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A terminal pair is recognized by the minors of the local primal.
For a product pair the reduced density is a tensor product of endpoint
supports, so a nontrivial first endpoint rules out a rank-one primal. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle Chart
open scoped Kronecker

variable {A B K : Type} [Field K]

def OneLine (F : Matrix (A × A) B K) : Prop :=
  F ≠ 0 ∧ ∀ i j a b, F i a * F j b = F i b * F j a

theorem Columns.line {F : Matrix (A × A) B K} {M : Matrix A A K}
    (h : Columns F M) (hm : M ≠ 0) : OneLine F := by
  obtain ⟨c,⟨b,hb⟩,h⟩ := h
  have eq (i : A × A) (b : B) : F i b = c b * M i.1 i.2 :=
    congrArg (fun X : Matrix A A K => X i.1 i.2) (h b)
  refine ⟨?_,fun i j a b => ?_⟩
  · intro hF
    exact (smul_ne_zero hb hm) ((h b).symm.trans (by rw [hF]; rfl))
  · simp only [eq]
    ring

theorem OneLine.column {F : Matrix (A × A) B K} (h : OneLine F) :
    ∃ M : Matrix A A K, Columns F M := by
  have hp : ∃ i b, F i b ≠ 0 := by
    by_contra! he
    exact h.1 (Matrix.ext he)
  obtain ⟨i,b,hb⟩ := hp
  refine ⟨ketColumn F b,fun j => F i j / F i b,⟨b,?_⟩,?_⟩
  · change F i b / F i b ≠ 0
    rw [div_self hb]
    exact one_ne_zero
  intro j
  ext u v
  change F (u,v) j = F i j / F i b * F (u,v) b
  rw [div_mul_eq_mul_div,eq_div_iff hb]
  exact (h.2 (u,v) i j b).trans (mul_comm _ _)

section Rank
variable [Fintype A] [Fintype B]

omit [Fintype A] in
theorem OneLine.rank_le {F : Matrix (A × A) B K} (h : OneLine F) : F.rank ≤ 1 := by
  obtain ⟨M,c,_,h⟩ := h.column
  have eq : F = vecMulVec (fun i => M i.1 i.2) c := by
    ext i j
    exact (congrArg (fun X : Matrix A A K => X i.1 i.2) (h j)).trans (mul_comm _ _)
  rw [eq]
  exact Matrix.rank_vecMulVec_le _ _

theorem product_not_line {P Q : Matrix A A K} {F : Matrix (A × A) B K}
    {G : Matrix B (A × A) K} {c : K} (hc : c ≠ 0) (hq : Transition.Support Q)
    (hP : 1 < P.rank) (e : F * G = c • (P ⊗ₖ Qᵀ)) :
    ¬ OneLine F := by
  have hp : ∃ i j, Q j i ≠ 0 := by
    by_contra! h
    exact hq.unit (by rw [show Q = 0 from Matrix.ext fun i j => h j i,Matrix.trace_zero])
  obtain ⟨i,j,hij⟩ := hp
  have eq : (F * G).submatrix (fun x => (x,i)) (fun y => (y,j)) = (c * Q j i) • P := by
    rw [e]
    ext x y
    change c * (P x y * Q j i) = (c * Q j i) * P x y
    ring
  have h := Matrix.rank_submatrix_le (F * G) (fun x => (x,i)) (fun y => (y,j))
  rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hc hij))] at h
  exact fun hf => hP.not_ge (h.trans ((Matrix.rank_mul_le_left _ _).trans hf.rank_le))

theorem line_recognizes_bond {P Q : Matrix A A K} {F : Matrix (A × A) B K} {pure : Prop}
    (hQ : Transition.Support Q)
    (hPure : pure → P.trace ≠ 1 ∧ ∃ M, M ≠ 0 ∧ Columns F M)
    (hProduct : ¬pure → P.trace ≠ 1 →
      1 < P.rank ∧ ∃ (G : Matrix B (A × A) K) (c : K), c ≠ 0 ∧ F * G = c • (P ⊗ₖ Qᵀ)) :
    (P.trace ≠ 1 ∧ OneLine F) ↔ pure := by
  constructor
  · rintro ⟨hd,hf⟩
    by_contra hn
    obtain ⟨hp,G,c,hc,e⟩ := hProduct hn hd
    exact product_not_line hc hQ hp e hf
  · intro hp
    obtain ⟨hd,M,hm,hf⟩ := hPure hp
    exact ⟨hd,hf.line hm⟩

omit [Fintype B] in
theorem trace_of_projective_steps [DecidableEq A] {r : ℕ}
    (M N : Fin r → Matrix A A K) (h : ∀ i, ∃ c : K, c ≠ 0 ∧ N i = c • M i) :
    (List.ofFn N).prod.trace ≠ 0 ↔ (List.ofFn M).prod.trace ≠ 0 := by
  choose c hc he using h
  have mult (r : ℕ) (c : Fin r → K) (P : Fin r → Matrix A A K) :
      (List.ofFn fun i => c i • P i).prod = (∏ i, c i) • (List.ofFn P).prod := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,ih]
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [show N = (fun i => c i • M i) from funext he,mult,Matrix.trace_smul,smul_eq_mul]
  exact mul_ne_zero_iff.trans ⟨And.right,fun z => ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => hc i),z⟩⟩

section Read
variable {X : Type} {enc : X → Word} {L : X → Type} {e : Index L} [∀ x, Field (L x)]
  (g : e.RingOps false (fun _ => True) enc)
  {P Q M : ∀ x, Matrix A A (L x)} {F : ∀ x, Matrix (A × A) B (L x)}
include g

theorem oneLine_test (hf : MatRead enc e F) : Tests enc (fun x => OneLine (F x)) :=
  (hf.eq (MatRead.zero g _ _)).not.and
    (Known.all fun i => Known.all fun j => Known.all fun a => Known.all fun b =>
      (g.mul (hf i a) (hf j b)).eq (g.mul (hf i b) (hf j a)))

theorem bond_test (hf : MatRead enc e F) (hp : MatRead enc e P) {p : X → Prop}
    (bond : ∀ x, ((P x).trace ≠ 1 ∧ OneLine (F x)) ↔ p x) : Tests enc p :=
  (((MatRead.trace g hp).eq g.one).not.and (oneLine_test g hf)).iff bond

/-- The actual numerical transfer uses the coefficient and its solved
inverse at pure visits, and the normalized trace at all other visits. -/
theorem read_primal_step [Nonempty B] (hf : MatRead enc e F)
    (hp : MatRead enc e P) (hq : MatRead enc e Q)
    (hP : ∀ x, Transition.Support (P x)) (hQ : ∀ x, Transition.Support (Q x))
    {p : X → Prop} (hpure : Tests enc p)
    (hPure : ∀ x, p x → (∃ N, Transition.Pure (P x) (Q x) (M x) N) ∧ Columns (F x) (M x)) :
    ∃ (W : ∀ x, Matrix A A (L x)) (R : ∀ x, MapOn A (L x)),
      MatRead enc e W ∧ MatRead enc e R ∧
      (∀ x, p x → ∃ c : L x, c ≠ 0 ∧ W x = c • M x) ∧
      ∀ x, Transition.Step (P x) (Q x) (W x) (R x) (p x) := by
  classical
  let Y := {x // p x}
  let r : Y → X := Subtype.val
  have org : Computes (enc ∘ r) (fun y => enc (r y)) := .identity _
  obtain ⟨W,N,hw,hn,hc,hWN,_⟩ := read_pure_visit (g.read r org)
    (hf.read r org) (hp.read r org) (hq.read r org) (fun y => hP (r y))
    (fun y => (hPure (r y) y.property).1) (fun y => (hPure (r y) y.property).2)
  let primal (x : X) : Matrix A A (L x) := if h : p x then W ⟨x,h⟩ else 0
  let transfer (x : X) : MapOn A (L x) :=
    if h : p x then Transition.C (W ⟨x,h⟩) (N ⟨x,h⟩) else Transition.Z (P x) (Q x)
  refine ⟨primal,transfer,?_,?_,?_,?_⟩
  · intro i j
    apply Index.Item.cases (p := p) hpure
    · exact (hw i j).cong fun y => by simp only [primal,dite_eq_left y.property]; rfl
    · exact (g.zero.read Subtype.val (.identity _)).cong fun y => by simp only [primal,dite_eq_right y.property]; rfl
  · intro i j
    apply Index.Item.cases (p := p) hpure
    · exact (pure_box_read (g.read r org) hw hn i j).cong
        fun y => by simp only [transfer,dite_eq_left y.property]; rfl
    · exact ((product_box_read g hp hq i j).read Subtype.val (.identity _)).cong
        fun y => by simp only [transfer,dite_eq_right y.property]
  · intro x h
    simpa only [primal,dite_eq_left h] using hc ⟨x,h⟩
  · intro x
    refine ⟨hP x,hQ x,?_,?_⟩
    · intro h
      refine ⟨N ⟨x,h⟩,?_,?_⟩
      · simpa only [primal,dite_eq_left h] using hWN ⟨x,h⟩
      · simp only [transfer,primal,dite_eq_left h]
    · intro h
      simp only [transfer,dite_eq_right h]

end Read
end Rank
end Holant.Oracle.Transfer
