import Holant.MachineTerminalCanonicalSlots
import Holant.MachineScanPlace
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! The centrality calculation for a terminal slot uses only polynomial
identities of its trace projection. It can therefore be transported
through the same valuation ring as the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Holant.Oracle.Chart.Transfer Descent Weyl
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D]
section
variable [CommRing K]

/-- The image of a matrix unit under a trace projector in flattened
coordinates. -/
def projectionEntry (Q : Matrix (D × D) (D × D) K) (a b : D) : Matrix D D K :=
  fun x y => Q (x,y) (a,b)

def casimir (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) : Matrix D D K :=
  ∑ a, ∑ b, projectionEntry Q a b * X * projectionEntry Q b a

def project (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) : Matrix D D K :=
  fun a b => ∑ c : D × D, Q (a,b) c * X c.1 c.2

def CasimirIdentity (Q : Matrix (D × D) (D × D) K) (P : Matrix D D K) (n : ℕ) : Prop :=
  ∀ X : Matrix D D K, (n : K)^2 • casimir Q (project Q X) =
    (project Q X).trace • P

def projectLinear (Q : Matrix (D × D) (D × D) K) : Matrix D D K →ₗ[K] Matrix D D K where
  toFun := project Q
  map_add' X Y := by
    ext a b
    simp [project,mul_add,Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp [project,Finset.mul_sum,mul_left_comm]

def casimirLinear (Q : Matrix (D × D) (D × D) K) : Matrix D D K →ₗ[K] Matrix D D K where
  toFun := casimir Q
  map_add' X Y := by
    simp [casimir,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp [casimir,Finset.smul_sum]

def traceMultiple (P : Matrix D D K) : Matrix D D K →ₗ[K] Matrix D D K where
  toFun X := X.trace • P
  map_add' X Y := by simp [Matrix.trace_add,add_smul]
  map_smul' c X := by simp [Matrix.trace_smul,smul_smul]

theorem casimirIdentity_of_units (Q : Matrix (D × D) (D × D) K) (P : Matrix D D K) (n : ℕ)
    (h : ∀ a b : D, (n : K)^2 • casimir Q (project Q (Matrix.single a b 1)) =
      (project Q (Matrix.single a b 1)).trace • P) :
    ∀ X : Matrix D D K, (n : K)^2 • casimir Q (project Q X) = (project Q X).trace • P := by
  let left := (n : K)^2 • (casimirLinear Q).comp (projectLinear Q)
  let right := (traceMultiple P).comp (projectLinear Q)
  have eq : left = right := by
    apply (Matrix.stdBasis K D D).ext
    rintro ⟨a,b⟩
    rw [Matrix.stdBasis_eq_single]
    exact h a b
  exact fun X => congrArg (fun f : Matrix D D K →ₗ[K] Matrix D D K => f X) eq

omit [DecidableEq D] in
theorem project_map {L : Type} [CommRing L] (f : K →+* L)
    (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) :
    (project Q X).map f = project (Q.map f) (X.map f) := by
  ext i j
  simp only [project,Matrix.map_apply,map_sum,map_mul]

omit [DecidableEq D] in
theorem project_reindex {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ D)
    (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) :
    project (Q.submatrix (e.prodCongr e) (e.prodCongr e)) (X.submatrix e e) =
      (project Q X).submatrix e e := by
  ext a b
  change (∑ c : E × E,Q (e a,e b) (e c.1,e c.2) * X (e c.1) (e c.2)) =
    ∑ c : D × D,Q (e a,e b) c * X c.1 c.2
  exact (e.prodCongr e).sum_comp (fun c => Q (e a,e b) c * X c.1 c.2)

omit [DecidableEq D] in
/-- The trace-dual matrix units remain dual after a reciprocal
rectangular change of coordinates. -/
theorem reciprocal_dual_sum {B : Type} [Fintype B] [DecidableEq B]
    (U : Matrix D B K) (V : Matrix B D K) (vu : V * U = 1) (i j k l : B) :
    (∑ a : D,∑ b : D,V i a * U b j * V k b * U a l) =
      (if i = l then 1 else 0) * (if k = j then 1 else 0) := by
  have left := congrFun (congrFun vu i) l
  have right := congrFun (congrFun vu k) j
  simp only [Matrix.mul_apply,Matrix.one_apply] at left right
  rw [← left,← right,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem project_single (Q : Matrix (D × D) (D × D) K) (a b : D) :
    project Q (Matrix.single a b 1) = projectionEntry Q a b := by
  ext i j
  simp [project,projectionEntry,Fintype.sum_prod_type,Matrix.single_apply,ite_and]

theorem reciprocal_projected_casimir {B : Type} [Fintype B] [DecidableEq B]
    (U : Matrix D B K) (V : Matrix B D K) (vu : V * U = 1)
    (Q : Matrix (B × B) (B × B) K) (X : Matrix B B K) :
    (∑ a : D,∑ b : D,
      project Q (V * Matrix.single a b (1 : K) * U) * X *
        project Q (V * Matrix.single b a (1 : K) * U)) = casimir Q X := by
  have coeff (a b : D) (i j : B) :
      (V * Matrix.single a b (1 : K) * U) i j = V i a * U b j := by
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · rw [Matrix.mul_single_apply_same,mul_one]
    · intro c _ ne
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ne,zero_mul]
  have projected (a b : D) : project Q (V * Matrix.single a b (1 : K) * U) =
      ∑ z : B × B,(V z.1 a * U b z.2) • projectionEntry Q z.1 z.2 := by
    ext i j
    rw [Matrix.sum_apply]
    unfold project
    apply Finset.sum_congr rfl
    intro z _
    rw [coeff,Matrix.smul_apply,smul_eq_mul,mul_comm]
    rfl
  let weight (z : D × D) (w : (B × B) × (B × B)) :=
    V w.1.1 z.1 * U z.2 w.1.2 * V w.2.1 z.2 * U z.1 w.2.2
  let term (w : (B × B) × (B × B)) :=
    projectionEntry Q w.1.1 w.1.2 * X * projectionEntry Q w.2.1 w.2.2
  have expand (a b : D) :
      project Q (V * Matrix.single a b (1 : K) * U) * X * project Q (V * Matrix.single b a (1 : K) * U) =
        ∑ w,weight (a,b) w • term w := by
    rw [Fintype.sum_prod_type,projected,projected,Matrix.sum_mul,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [weight,term,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_assoc]
    congr 1
    ring
  have contract (w : (B × B) × (B × B)) :
      ∑ z,weight z w = if w.2 = w.1.swap then 1 else 0 := by
    obtain ⟨⟨i,j⟩,k,l⟩ := w
    rw [Fintype.sum_prod_type]
    change (∑ a : D,∑ b : D,V i a * U b j * V k b * U a l) =
      if (k,l) = (j,i) then 1 else 0
    rw [reciprocal_dual_sum U V vu]
    by_cases h : i = l
    · subst l
      simp
    · simp [h,Ne.symm h]
  simp_rw [expand]
  rw [← Fintype.sum_prod_type (fun z : D × D => ∑ w,weight z w • term w),Finset.sum_comm]
  simp_rw [← Finset.sum_smul,contract]
  calc
    _ = ∑ i : B × B,term (i,i.swap) := by
      rw [Fintype.sum_prod_type (α₁ := B × B)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single_of_mem i.swap (Finset.mem_univ _)]
      · simp
      · intro j _ ne
        simp [ne]
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

omit [DecidableEq D] in
theorem casimir_reindex {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ D)
    (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) :
    casimir (Q.submatrix (e.prodCongr e) (e.prodCongr e)) (X.submatrix e e) =
      (casimir Q X).submatrix e e := by
  have entry (a b : E) : projectionEntry (Q.submatrix (e.prodCongr e) (e.prodCongr e)) a b =
      (projectionEntry Q (e a) (e b)).submatrix e e := rfl
  unfold casimir
  ext i j
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,entry,Matrix.submatrix_mul_equiv]
  rw [← e.sum_comp (fun a => ∑ b : D,
    (projectionEntry Q a b * X * projectionEntry Q b a) (e i) (e j))]
  apply Finset.sum_congr rfl
  intro a _
  exact e.sum_comp (fun b => (projectionEntry Q (e a) b * X * projectionEntry Q b (e a)) (e i) (e j))

omit [DecidableEq D] in
theorem CasimirIdentity.reindex {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ D)
    {Q : Matrix (D × D) (D × D) K} {P : Matrix D D K} {n : ℕ}
    (h : CasimirIdentity Q P n) :
    CasimirIdentity (Q.submatrix (e.prodCongr e) (e.prodCongr e)) (P.submatrix e e) n := by
  intro X
  let Y := X.submatrix e.symm e.symm
  have xy : Y.submatrix e e = X := by
    ext a b
    simp [Y]
  have trace_reindex (A : Matrix D D K) : (A.submatrix e e).trace = A.trace :=
    e.sum_comp (fun i => A i i)
  have t := congrArg (fun M : Matrix D D K => M.submatrix e e) (h Y)
  change (n : K)^2 • (casimir Q (project Q Y)).submatrix e e =
    (project Q Y).trace • P.submatrix e e at t
  rw [← trace_reindex (project Q Y),
    ← casimir_reindex e,← project_reindex e,xy] at t
  exact t

omit [DecidableEq D] in
theorem casimir_map {L : Type} [CommRing L] (f : K →+* L)
    (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) :
    (casimir Q X).map f = casimir (Q.map f) (X.map f) := by
  ext i j
  simp only [casimir,Matrix.map_apply,Matrix.sum_apply,map_sum,Matrix.mul_apply,map_mul,
    projectionEntry]

omit [DecidableEq D] in
theorem casimir_along {Ω : Type} [Field Ω] (v : Place Ω)
    {Q : Matrix (D × D) (D × D) ℂ} {R : Matrix (D × D) (D × D) Ω}
    {X : Matrix D D ℂ} {Y : Matrix D D Ω}
    (hq : Along v Q R) (hx : Along v X Y) :
    Along v (casimir Q X) (casimir R Y) := by
  obtain ⟨A,rfl,rfl⟩ := hq
  obtain ⟨B,rfl,rfl⟩ := hx
  exact ⟨casimir A B,casimir_map v.A.subtype A B,casimir_map v.reduce A B⟩

omit [Fintype D] [DecidableEq D] in
theorem projectionEntry_along {Ω : Type} [Field Ω] (v : Place Ω)
    {Q : Matrix (D × D) (D × D) ℂ} {R : Matrix (D × D) (D × D) Ω}
    (h : Along v Q R) (a b : D) :
    Along v (projectionEntry Q a b) (projectionEntry R a b) := by
  obtain ⟨A,rfl,rfl⟩ := h
  exact ⟨projectionEntry A a b,rfl,rfl⟩

omit [Fintype D] [DecidableEq D] in
theorem same_along {Ω : Type} [Field Ω] {v : Place Ω}
    {X : Matrix D D ℂ} {Y Z : Matrix D D Ω} (h : Along v X Y) (k : Along v X Z) :
    Y = Z := by
  obtain ⟨A,hA,rfl⟩ := h
  obtain ⟨B,hB,rfl⟩ := k
  have eq : A = B := Matrix.ext fun i j => Subtype.ext (congrFun (congrFun (hA.trans hB.symm) i) j)
  rw [eq]

omit [DecidableEq D] in
theorem projectionEntries_commute_specialize {Ω : Type} [Field Ω] (v : Place Ω)
    {Q P : Matrix (D × D) (D × D) ℂ} {R S : Matrix (D × D) (D × D) Ω}
    (hq : Along v Q R) (hp : Along v P S)
    (commute : ∀ a b c d, Commute (projectionEntry Q a b) (projectionEntry P c d)) :
    ∀ a b c d, Commute (projectionEntry R a b) (projectionEntry S c d) := by
  intro a b c d
  have l := projectionEntry_along v hq a b
  have r := projectionEntry_along v hp c d
  have lr := l.mul r
  rw [(commute a b c d).eq] at lr
  exact same_along lr (r.mul l)

omit [DecidableEq D] in
theorem project_along {Ω : Type} [Field Ω] (v : Place Ω)
    {Q : Matrix (D × D) (D × D) ℂ} {R : Matrix (D × D) (D × D) Ω}
    {X : Matrix D D ℂ} {Y : Matrix D D Ω}
    (hq : Along v Q R) (hx : Along v X Y) :
    Along v (project Q X) (project R Y) := by
  obtain ⟨A,rfl,rfl⟩ := hq
  obtain ⟨B,rfl,rfl⟩ := hx
  exact ⟨project A B,project_map v.A.subtype A B,project_map v.reduce A B⟩

/-- This identity may be checked on the complex standard tensor frame
and specialized without choosing integral matrix units. -/
theorem CasimirIdentity.specialize {Ω : Type} [Field Ω] (v : Place Ω)
    {Q : Matrix (D × D) (D × D) ℂ} {R : Matrix (D × D) (D × D) Ω}
    {P : Matrix D D ℂ} {S : Matrix D D Ω} {n : ℕ}
    (hq : Along v Q R) (hp : Along v P S) (h : CasimirIdentity Q P n) :
    CasimirIdentity R S n := by
  -- Only the projected matrix units have to lift to the valuation ring.
  apply casimirIdentity_of_units
  intro a b
  rw [project_single]
  have unit := projectionEntry_along v hq a b
  have tr : Scalar v (projectionEntry Q a b).trace (projectionEntry R a b).trace := by
    obtain ⟨A,hA,rA⟩ := unit
    exact ⟨A.trace,by rw [AddMonoidHom.map_trace,hA],by rw [AddMonoidHom.map_trace,rA]⟩
  have left := (casimir_along v hq unit).smul ((Scalar.nat v n).pow 2)
  have test := h (Matrix.single a b 1)
  rw [project_single] at test
  rw [test] at left
  exact same_along left (hp.smul tr)

omit [DecidableEq D] in
/-- Central elements commute through the quadratic expression. -/
theorem casimir_central (Q : Matrix (D × D) (D × D) K)
    (P X : Matrix D D K)
    (supported : ∀ a b, P * projectionEntry Q a b = projectionEntry Q a b)
    (commutes : ∀ a b, Commute X (projectionEntry Q a b)) :
    casimir Q X = casimir Q P * X := by
  unfold casimir
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have c := (commutes b a).eq
  calc
    _ = projectionEntry Q a b * (X * projectionEntry Q b a) := by rw [Matrix.mul_assoc]
    _ = projectionEntry Q a b * (projectionEntry Q b a * X) := by rw [c]
    _ = (projectionEntry Q a b * P * projectionEntry Q b a) * X := by
      rw [Matrix.mul_assoc (projectionEntry Q a b) P, supported,Matrix.mul_assoc]

end

omit [DecidableEq D] in
/-- The normalized Casimir identity forces the centre of a slot algebra
to consist of scalar multiples of its sector projection. -/
theorem central_scalar_of_casimir
    [Field K]
    (Q : Matrix (D × D) (D × D) K) (P X : Matrix D D K) (n r : ℕ)
    (scalar : (r : K) ≠ 0)
    (fixed : P * X = X)
    (supported : ∀ a b, P * projectionEntry Q a b = projectionEntry Q a b)
    (commutes : ∀ a b, Commute X (projectionEntry Q a b))
    (identity : (n : K)^2 • casimir Q X = X.trace • P)
    (unit : (n : K)^2 • casimir Q P = (r : K) • P) :
    X = ((r : K)⁻¹ * X.trace) • P := by
  have h := identity
  rw [casimir_central Q P X supported commutes,← Matrix.smul_mul,unit,Matrix.smul_mul,fixed] at h
  have t : (r : K)⁻¹ • ((r : K) • X) = (r : K)⁻¹ • (X.trace • P) := congrArg ((r : K)⁻¹ • ·) h
  simpa only [smul_smul,inv_mul_cancel₀ scalar,one_smul] using t

omit [DecidableEq D] in
theorem central_scalar_of_identity [Field K]
    (Q : Matrix (D × D) (D × D) K) (P X : Matrix D D K) (n r : ℕ)
    (scalar : (r : K) ≠ 0) (h : CasimirIdentity Q P n)
    (sector : project Q P = P) (dimension : P.trace = (r : K))
    (fixed : P * X = X) (projected : project Q X = X)
    (supported : ∀ a b, P * projectionEntry Q a b = projectionEntry Q a b)
    (commutes : ∀ a b, Commute X (projectionEntry Q a b)) :
    X = ((r : K)⁻¹ * X.trace) • P := by
  apply central_scalar_of_casimir Q P X n r scalar fixed supported commutes
  · simpa only [projected] using h X
  · simpa only [sector,dimension] using h P

end Holant.Oracle.Chart.JointFrame
