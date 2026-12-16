import Holant.MatchedProjection

/-!
# Diagonal matched states are block rank one

Compressing against a right shared matrix unit extracts the corresponding
left unit with its spectator density. In a diagonal state these units are
diagonal. The off-diagonal shared units square to zero and thus vanish.
The remaining terms have disjoint supports on both sides, giving rank one
on every nonempty component, even with zero marginals.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Channel Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

def Diagonal {U : Type} (M : Op U) : Prop := ∀ x y, x ≠ y → M x y = 0

omit [Fintype X] in
theorem diagonal_contraction {R : Op (X × Y)} (h : Diagonal R) (B : Op Y) :
    Diagonal (contraction R B) := by
  intro x y hxy
  simp only [contraction,Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro a _
  rw [h (x,a) (y,b) (fun e => hxy (congrArg Prod.fst e)),zero_mul]

theorem diagonal_product {A : Op X} (h : Diagonal A) (B : Op X) (x : X) :
    (A * B) x x = A x x * B x x := by
  rw [Matrix.mul_apply,Finset.sum_eq_single x]
  · intro y _ hy
    rw [h x y hy.symm,zero_mul]
  · exact fun hn => (hn (Finset.mem_univ x)).elim

namespace Slice

variable (M : Blocks X Y)

def LeftClassical := ∀ D, Diagonal (applyK M.kraus D)

theorem left_diagonal (h : Diagonal M.rho) : LeftClassical M := by
  intro D
  rw [← contraction_choi]
  exact diagonal_contraction h D

theorem right_diagonal (h : Diagonal M.rho) : LeftClassical M.reverse := by
  intro D
  rw [M.applyK_reverse,← contraction_choi]
  apply diagonal_contraction
  rintro ⟨b,x⟩ ⟨a,y⟩ hn
  change Diagonal (choi M.kraus) at h
  rw [choi_adj,h (x,b) (y,a) (by
    intro e
    exact hn (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))),star_zero]

def spectator (i : Fin M.n) (a d : M.A i) : Op X :=
  ∑ b : M.B i, (M.beta i).mass b • M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩

def scalar (i : Fin M.n) (a d : M.A i) :=
  M.p.mass i * (M.eta i).coeff a * (M.eta i).coeff d

theorem scalar_ne (i : Fin M.n) (a d : M.A i) : scalar M i a d ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (M.p.coeff_ne_zero i))
    ((M.eta i).coeff_ne_zero a)) ((M.eta i).coeff_ne_zero d)

theorem extract (i : Fin M.n) (a d : M.A i) :
    applyK M.kraus (M.reverse.shared i a d) = scalar M i a d • spectator M i a d := by
  classical
  rw [M.original_formula,Finset.sum_eq_single i]
  · simp [M.read_same,ite_smul]
    rw [Blocks.shared,spectator,Finset.smul_sum]
    have hg : ∀ f : M.B i → Op X,
        gamma (sigma M.kraus) (∑ b, f b) = ∑ b, gamma (sigma M.kraus) (f b) := by
      intro f
      simp only [gamma,Matrix.mul_sum,Matrix.sum_mul]
    rw [hg]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [M.gamma_unit,smul_smul]
    apply congrArg (· • M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩)
    simp only [Blocks.amplitude,scalar,Amplitudes.mass]
    ring
  · intro j _ hj
    simp only [M.read_ne j i hj,zero_smul,Finset.sum_const_zero]
  · simp

theorem diagonal (h : LeftClassical M) (i : Fin M.n) (a d : M.A i) :
    Diagonal (spectator M i a d) := by
  intro x y hxy
  have hz := h (M.reverse.shared i a d) x y hxy
  rw [extract,Matrix.smul_apply,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (scalar_ne _ _ _ _)

abbrev Tag (M : Blocks X Y) := Σ i, M.A i

theorem annihilate (i j : Fin M.n) (a d : M.A i) (u v : M.A j)
    (h : (⟨i,d⟩ : Tag M) ≠ ⟨j,u⟩) :
    spectator M i a d * spectator M j u v = 0 := by
  rw [spectator,spectator,Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro b _
  rw [Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro c _
  rw [Matrix.smul_mul,Matrix.mul_smul]
  have hn : (⟨i,d,b⟩ : M.AB) ≠ ⟨j,u,c⟩ := fun he =>
    h (congrArg (fun z : M.AB => (⟨z.1,z.2.1⟩ : Tag M)) he)
  simp only [Frame.unit_mul,hn,↓reduceIte,smul_zero]

theorem offdiag (h : LeftClassical M) (i : Fin M.n) (a d : M.A i) (hne : a ≠ d)
    (x : X) : spectator M i a d x x = 0 := by
  have hz := annihilate M i i a d a d (by simpa using hne.symm)
  have he := diagonal_product (diagonal M h i a d) (spectator M i a d) x
  rw [hz,Matrix.zero_apply] at he
  exact (mul_self_eq_zero.mp he.symm)

def part (q : Tag M) (x : X) := spectator M q.1 q.2 q.2 x x

theorem disjoint (h : LeftClassical M) {q t : Tag M} (hne : q ≠ t) (x : X) :
    part M q x * part M t x = 0 := by
  unfold part
  rw [← diagonal_product (diagonal M h _ _ _),annihilate M _ _ _ _ _ _ hne,Matrix.zero_apply]


theorem collected (i : Fin M.n) (a d : M.A i) (x : X) (y : Y) :
    (∑ b : M.B i, ∑ c : M.C i,
      (M.wt i b c a d • M.pair i b c a d) (x,y) (x,y)) =
      scalar M i a d * spectator M i a d x x * spectator M.reverse i d a y y := by
  change _ = scalar M i a d * spectator M i a d x x *
    (∑ c : M.C i, (M.theta i).mass c • M.R.bar.unit ⟨i,d,c⟩ ⟨i,a,c⟩) y y
  simp only [spectator,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Frame.bar_unit,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro c _
  refine Finset.sum_congr rfl ?_
  intro b _
  simp only [Blocks.pair,Matrix.kronecker_apply,Blocks.wt,scalar]
  ring

theorem entry (h : Diagonal M.rho) (x : X) (y : Y) :
    M.rho (x,y) (x,y) =
      ∑ q : Tag M, scalar M q.1 q.2 q.2 * part M q x * part M.reverse q y := by
  rw [M.expansion,Fintype.sum_sigma]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hc := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (p : M.B i × M.C i) (q : M.A i × M.A i) =>
      (M.wt i p.1 p.2 q.1 q.2 • M.pair i p.1 p.2 q.1 q.2) (x,y) (x,y))
  simp only [Fintype.sum_prod_type] at hc
  rw [hc]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.sum_eq_single a]
  · exact collected M i a a x y
  · intro d _ hd
    rw [collected,offdiag M (left_diagonal M h) _ _ _ hd.symm,mul_zero,zero_mul]
  · exact fun hn => (hn (Finset.mem_univ a)).elim

theorem find_component (h : Diagonal M.rho) {x : X} {y : Y}
    (hx : M.rho (x,y) (x,y) ≠ 0) :
    ∃ q : Tag M, part M q x ≠ 0 ∧ part M.reverse q y ≠ 0 := by
  rw [entry M h] at hx
  obtain ⟨q,_,hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hq
  exact ⟨q,(mul_ne_zero_iff.mp h1).2,h2⟩

theorem entry_in_component (h : Diagonal M.rho) {q : Tag M} {x : X}
    (hx : part M q x ≠ 0) (y : Y) :
    M.rho (x,y) (x,y) = scalar M q.1 q.2 q.2 * part M q x * part M.reverse q y := by
  rw [entry M h,Finset.sum_eq_single q]
  · intro t _ ht
    have hz := (mul_eq_zero.mp (disjoint M (left_diagonal M h) ht x)).resolve_right hx
    rw [hz,mul_zero,zero_mul]
  · exact fun hn => (hn (Finset.mem_univ q)).elim

theorem minors (h : Diagonal M.rho) {x x' : X} {y : Y}
    (hx : M.rho (x,y) (x,y) ≠ 0) (hx' : M.rho (x',y) (x',y) ≠ 0) (z : Y) :
    M.rho (x,y) (x,y) * M.rho (x',z) (x',z) =
    M.rho (x',y) (x',y) * M.rho (x,z) (x,z) := by
  obtain ⟨q,hq,hy⟩ := find_component M h hx
  obtain ⟨t,ht,hy'⟩ := find_component M h hx'
  have he : q = t := by
    by_contra hne
    exact mul_ne_zero hy hy' (disjoint M.reverse (right_diagonal M h) hne y)
  subst t
  rw [entry_in_component M h hq,entry_in_component M h ht,entry_in_component M h ht,
    entry_in_component M h hq]
  ac_rfl

end Slice

/-- The positive matrix test of Section 4, phrased for the diagonal density. -/
theorem matched_minors {R : Op (X × Y)} (hm : Matched R) (h : Diagonal R)
    {x x' : X} {y : Y} (hx : R (x,y) (x,y) ≠ 0) (hx' : R (x',y) (x',y) ≠ 0) (z : Y) :
    R (x,y) (x,y) * R (x',z) (x',z) = R (x',y) (x',y) * R (x,z) (x,z) := by
  obtain ⟨M,rfl⟩ := hm
  exact Slice.minors M h hx hx' z

end Holant.ClassicalSum

