import Holant.ClassicalDistribution

/-!
# Matched witnesses for rectangular relations

Disjoint nonempty rectangles give matched classical blocks with uniform
spectators. This is a support-only realization. It is used for incidence
relations on the labels of a matrix splitting.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Channel Matrix
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y]

def Supported (r : X → Y → Prop) : Prop :=
  ∃ g : X → Y → ℝ, Tested g ∧ ∀ x y, g x y ≠ 0 ↔ r x y

def uniform [Fintype I] (h : Nonempty I) : Amplitudes I :=
  amplitude (fun _ => 1) (fun _ => one_pos)
    (Finset.sum_pos (fun _ _ => one_pos) ⟨Classical.choice h,Finset.mem_univ _⟩)

structure DisjointBlocks (X Y : Type) where
  n : ℕ
  b : Fin n → ℕ
  c : Fin n → ℕ
  left : ∀ i, Fin (b i) → X
  right : ∀ i, Fin (c i) → Y
  lid : ∀ i j x y, left i x = left j y → i = j
  rid : ∀ i j x y, right i x = right j y → i = j
  linj : ∀ i, Function.Injective (left i)
  rinj : ∀ i, Function.Injective (right i)
  lne : ∀ i, Nonempty (Fin (b i))
  rne : ∀ i, Nonempty (Fin (c i))

namespace DisjointBlocks

variable (P : DisjointBlocks X Y)

def placement {n : ℕ} {b : Fin n → ℕ} (p : ∀ i, Fin (b i) → X)
    (h : ∀ i j x y, p i x = p j y → i = j) (hi : ∀ i, Function.Injective (p i)) :
    Frame X (Σ i, Fin 1 × Fin (b i)) :=
  standard (fun z => p z.1 z.2.2) (by
    rintro ⟨i,x,a⟩ ⟨j,y,d⟩ e
    have he := h i j a d e
    subst j
    have hd : a = d := hi i e
    subst d
    rw [Subsingleton.elim x y])

def model (h : Nonempty (Fin P.n)) : Blocks X Y where
  n := P.n
  a _ := 1
  b := P.b
  c := P.c
  p := uniform h
  eta _ := trivialAmplitude
  beta i := uniform (P.lne i)
  theta i := uniform (P.rne i)
  L := placement P.left P.lid P.linj
  R := placement P.right P.rid P.rinj

variable (h : Nonempty (Fin P.n))

theorem live (a : (P.model h).BC) (x : X) (y : Y) :
    (P.model h).kraus a x y ≠ 0 ↔
      P.left a.1 a.2.1 = x ∧ P.right a.1 a.2.2 = y := by
  rw [Blocks.kraus,Matrix.of_apply]
  let M := P.model h
  change (∑ i : Fin 1, M.p.coeff a.1 * (M.beta a.1).coeff a.2.1 *
    (M.theta a.1).coeff a.2.2 * (M.eta a.1).coeff i *
      M.L.vec ⟨a.1,i,a.2.1⟩ x * M.R.vec ⟨a.1,i,a.2.2⟩ y) ≠ 0 ↔ _
  rw [Fin.sum_univ_one]
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (M.p.coeff_ne_zero a.1) ((M.beta a.1).coeff_ne_zero a.2.1))
    ((M.theta a.1).coeff_ne_zero a.2.2)) ((M.eta a.1).coeff_ne_zero (0 : Fin 1))
  rw [mul_ne_zero_iff,mul_ne_zero_iff,and_iff_right hn]
  simp [M,model,placement,standard]

theorem diagonal : Diagonal (P.model h).rho := by
  rintro ⟨x,y⟩ ⟨z,w⟩ hne
  apply Finset.sum_eq_zero
  intro a _
  by_contra hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx,hy⟩ := (P.live h a x y).mp h1
  obtain ⟨hz,hw⟩ := (P.live h a z w).mp (star_ne_zero.mp h2)
  exact hne (Prod.ext (hx.symm.trans hz) (hy.symm.trans hw))

def occupied (x : X) (y : Y) := ∃ i b c, P.left i b = x ∧ P.right i c = y

theorem supports : Supported P.occupied := by
  by_cases hh : Nonempty (Fin P.n)
  · let M := P.model hh
    let g := fun x y => ∑ a, Complex.normSq (M.kraus a x y)
    refine ⟨g,?_,?_⟩
    · intro _ _ _
      refine ⟨M.rho,1,one_ne_zero,⟨M,rfl⟩,P.diagonal hh,?_⟩
      intro x y
      simp only [Blocks.rho,choi,Matrix.of_apply,g,Complex.star_def,Complex.mul_conj,
        Complex.ofReal_sum,one_mul]
    intro x y
    constructor
    · intro hn
      obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact ⟨a.1,a.2.1,a.2.2,(P.live hh a x y).mp (Complex.normSq_eq_zero.not.mp ha)⟩
    rintro ⟨i,b,c,hb,hc⟩
    let a : M.BC := ⟨i,b,c⟩
    exact (Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (M.kraus j x y))
      ⟨a,Finset.mem_univ _,Complex.normSq_pos.mpr ((P.live hh a x y).mpr ⟨hb,hc⟩)⟩).ne'
  exact ⟨fun _ _ => 0,fun _ _ hn => (hn rfl).elim,fun _ _ =>
    ⟨fun hn => (hn rfl).elim,fun ⟨i,_⟩ => (hh ⟨i⟩).elim⟩⟩

end DisjointBlocks

theorem supported_of_rectangle (r : X → Y → Prop)
    (hr : ∀ x x' y y', r x y → r x' y → r x y' → r x' y') :
    Supported r := by
  let row := fun x => Finset.univ.filter (r x)
  have mem (x : X) (y : Y) : y ∈ row x ↔ r x y := by simp [row]
  have unique (x x' : X) (y : Y) (h : y ∈ row x) (h' : y ∈ row x') :
      row x = row x' := by
    ext y'
    simp only [mem] at *
    exact ⟨hr x x' y y' h h',hr x' x y y' h' h⟩
  let S := Finset.univ.filter fun x => (row x).Nonempty
  let T := S.image row
  let e := (Fintype.equivFin (↥T)).symm
  let A := fun i => S.filter fun x => row x = (e i).val
  let B := fun i => (e i).val
  let a := fun i => (Fintype.equivFin (↥(A i))).symm
  let b := fun i => (Fintype.equivFin (↥(B i))).symm
  let left := fun i j => (a i j).val
  let right := fun i j => (b i j).val
  have ha (i j) : row (left i j) = B i := (Finset.mem_filter.mp (a i j).property).2
  have hb (i j) : right i j ∈ B i := (b i j).property
  have hex (i) : ∃ x ∈ S, row x = B i := Finset.mem_image.mp (e i).property
  let P : DisjointBlocks X Y := {
    n := Fintype.card (↥T)
    b := fun i => Fintype.card (↥(A i))
    c := fun i => Fintype.card (↥(B i))
    left := left
    right := right
    lid := fun i k x y h => e.injective (Subtype.ext
      ((ha i x).symm.trans ((congrArg row h).trans (ha k y))))
    rid := by
      intro i k x y h
      obtain ⟨u,_,hu⟩ := hex i
      obtain ⟨v,_,hv⟩ := hex k
      apply e.injective
      apply Subtype.ext
      change B i = B k
      rw [← hu,← hv]
      apply unique u v (right i x)
      · rw [hu]; exact hb i x
      rw [hv,h]
      exact hb k y
    linj := fun i _ _ h => (a i).injective (Subtype.ext h)
    rinj := fun i _ _ h => (b i).injective (Subtype.ext h)
    lne := by
      intro i
      obtain ⟨x,hx,he⟩ := hex i
      exact ⟨(a i).symm ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩⟩
    rne := by
      intro i
      obtain ⟨x,hx,he⟩ := hex i
      obtain ⟨y,hy⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨(b i).symm ⟨y,he ▸ hy⟩⟩ }
  have hr' : r = P.occupied := by
    funext x y
    apply propext
    rw [← mem]
    constructor
    · intro hy
      have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy⟩
      let u : ↥T := ⟨row x,Finset.mem_image_of_mem row hx⟩
      let i := e.symm u
      have hi : row x = B i := by simp [B,i,u]
      let p : ↥(A i) := ⟨x,Finset.mem_filter.mpr ⟨hx,hi⟩⟩
      let q : ↥(B i) := ⟨y,hi ▸ hy⟩
      exact ⟨i,(a i).symm p,(b i).symm q,congrArg Subtype.val ((a i).apply_symm_apply p),
        congrArg Subtype.val ((b i).apply_symm_apply q)⟩
    rintro ⟨i,p,q,rfl,rfl⟩
    change right i q ∈ row (left i p)
    rw [ha]
    exact hb i q
  rw [hr']
  exact P.supports

end Holant.ClassicalSum

