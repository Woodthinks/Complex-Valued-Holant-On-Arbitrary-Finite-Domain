import Holant.TableIteration
import Holant.TableField
import Holant.GramInverse

/-! Exact stack programs for the scaled inverse on the range of a
positive Gram matrix. Singular samples and a zero Gram matrix are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Oracle

open Holant.Leverrier

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {n : X → ℕ} {A : Type} [CommRing A] {d : ℕ} {B : Frame d A} {φ : A →+* ℂ}
  {M : (x : X) → Matrix (Fin (n x)) (Fin (n x)) A}

theorem Access.pivot_image (φ : A →+* ℂ) (hn : Unary ε ok enc n)
    (h : Access ε ok enc B M) {r : X → ℕ} (hr : Unary ε ok enc r)
    (le : ∀ x, r x ≤ n x) :
    Exact ε ok enc B φ (fun x => pivot (φ.mapMatrix (M x)) (r x)) :=
  (Exact.image φ (Access.pivots hn hr h le)).cong fun _ => map_pivot _ _ _

open Classical in
private theorem fin_mask {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) (r : ℕ) :
    mask Z r = ∏ i : Fin m, if r < i.val ∧ pivot Z i.val ≠ 0 then 0 else 1 := by
  unfold mask
  rw [Fintype.card_fin]

private theorem fin_solve {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    solve Z = ∑ k : Fin m, weight Z k.val • stage Z k.val := by
  unfold solve
  rw [Fintype.card_fin]

theorem Access.mask_image (inj : Function.Injective φ) (hn : Unary ε ok enc n)
    (h : Access ε ok enc B M) {r : X → ℕ} (hr : Unary ε ok enc r) :
    Exact ε ok enc B φ (fun x => mask (φ.mapMatrix (M x)) (r x)) := by
  classical
  simp only [fin_mask]
  apply Exact.product _ hn
  have t := Builds.base (ε := ε) (ok := ok) enc n
  have j := Unary.index (ε := ε) (ok := ok) enc n
  have p := Access.pivot_image φ (hn.atBase n) (M := fun y => M y.1)
    (h.read Sigma.fst t) j (fun y => y.2.isLt.le)
  have e := ((hr.atBase n).lt j).and (p.isZero inj).not
  exact e.exactValue (.zero _ B φ) (.one _ B φ)

theorem Access.weight_image (inj : Function.Injective φ) (hn : Unary ε ok enc n)
    (h : Access ε ok enc B M) {r : X → ℕ} (hr : Unary ε ok enc r)
    (le : ∀ x, r x ≤ n x) :
    Exact ε ok enc B φ (fun x => weight (φ.mapMatrix (M x)) (r x)) := by
  have t := Exact.natural B φ (hr.add (.const _ 1)).binary
  have e := (pivot_image φ hn h hr le).totalInv inj
  exact ((mask_image inj hn h hr).mul (t.mul e)).cong fun _ => by
    simp only [weight,div_eq_mul_inv]

theorem Access.solve_image (inj : Function.Injective φ) (hn : Unary ε ok enc n)
    (h : Access ε ok enc B M) :
    FieldAccess ε ok enc B φ (fun x => solve (φ.mapMatrix (M x))) := by
  intro Y code a i j ha hi hj
  simp only [fin_solve,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  let m := fun y => n (a y)
  have hm := hn.read a ha
  apply Exact.sum _ hm
  have k := Unary.index (ε := ε) (ok := ok) code m
  have z : Access ε ok (atIndex code m) B (fun u => M (a u.1)) :=
    h.read (fun u : Range m => a u.1) (ha.atBase m)
  have le : ∀ y : Range m, y.2.val ≤ n (a y.1) := fun y => y.2.isLt.le
  have w := weight_image inj (hm.atBase m) (M := fun u => M (a u.1)) z k le
  have g : Access ε ok (atIndex code m) B (fun u => stage (M (a u.1)) u.2.val) :=
    stages (hm.atBase m) k (M := fun u => M (a u.1)) z le
  have b := g (fun u : Range m => u) (fun u => i u.1) (fun u => j u.1) (Builds.identity _) (hi.atBase m) (hj.atBase m)
  apply w.mul
  apply (Exact.image φ b).cong
  intro u
  exact congrArg (fun Z : Matrix (Fin (m u.1)) (Fin (m u.1)) ℂ => Z (i u.1) (j u.1)) (map_stage φ (M (a u.1)) u.2.val)

theorem FieldAccess.solve_scaled {G : (x : X) → Matrix (Fin (n x)) (Fin (n x)) ℂ}
    (inj : Function.Injective φ) (hn : Unary ε ok enc n) (h : FieldAccess ε ok enc B φ G) :
    ∃ b : X → ℂ, (∀ x, b x ≠ 0) ∧ FieldAccess ε ok enc B φ
      (fun x => b x • solve (b x • G x)) := by
  obtain ⟨N,b,hu,hb,h₀,hmap⟩ := h.clear hn
  refine ⟨_,h₀,?_⟩
  intro Y code a i j ha hi hj
  have u := Access.solve_image inj hn hu a i j ha hi hj
  exact ((Exact.image φ (hb.read a ha)).mul u).cong fun _ => by
    simp only [hmap,Matrix.smul_apply,smul_eq_mul]

end Holant.Oracle
