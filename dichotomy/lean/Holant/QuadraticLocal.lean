import Holant.QuadraticWeights

/-!
# Local constraints and product domains

A bounded local equation is a coset of a subgroup. Its color is the membership
table of that coset. Pullback by an additive map covers projections, repeated
variables and equality identifications. On a product domain the initial list
uses only one-coordinate vectors and the order is a product of local orders.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G A K : Type} [AddCommGroup G] [AddCommGroup A] [Field K] {b : ℕ}

namespace Equation

variable (E : Equation A b)

def pull (f : G →+ A) : Equation G b where
  C := E.C
  code := {
    color := fun z => E.code.color (f z)
    kernel := E.code.kernel.comap f
    sub_mem_kernel := by
      intro x y
      change f (x-y) ∈ E.code.kernel ↔ E.code.color (f x) = E.code.color (f y)
      rw [map_sub,E.code.sub_mem_kernel]
  }
  bound := by
    intro s hs
    apply E.bound
    intro c hc
    obtain ⟨x,hx⟩ := hs c hc
    exact ⟨f x,hx⟩
  target := E.target

theorem pull_holds (f : G →+ A) (z : G) : (E.pull f).Holds z ↔ E.Holds (f z) := Iff.rfl

variable (H : AddSubgroup A) [DecidablePred (· ∈ H)]

def cosets : Coloring A (A → Bool) where
  color z y := decide (y-z ∈ H)
  kernel := H
  sub_mem_kernel x y := by
    constructor
    · intro h
      funext z
      simp only [decide_eq_decide]
      constructor
      · intro hz
        rw [show z-y = (z-x)+(x-y) by abel]
        exact H.add_mem hz h
      · intro hz
        rw [show z-x = (z-y)-(x-y) by abel]
        exact H.sub_mem hz h
    · intro h
      have hx := congrFun h x
      simpa only [sub_self,H.zero_mem,decide_true,true_eq_decide_iff] using hx

variable [Fintype A] (hb : Fintype.card A ≤ b)

def coset (a : A) : Equation A b where
  C := A → Bool
  code := cosets H
  target := (cosets H).color a
  bound := by
    intro s hs
    have hsub : s ⊆ Finset.univ.image (cosets H).color := by
      intro c hc
      obtain ⟨z,hz⟩ := hs c hc
      exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,hz⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans ((Finset.card_univ).le.trans hb))

theorem coset_holds (a z : A) : (coset H hb a).Holds z ↔ z-a ∈ H :=
  ((cosets H).sub_mem_kernel z a).symm

end Equation

namespace Weight

def pull (w : Weight A K b) (f : G →+ A) : Weight G K b where
  eqn := w.eqn.pull f
  val z := w.val (f z)
  support z := w.support (f z)
  quadratic := by
    intro z hz
    obtain ⟨Q,hQ⟩ := w.quadratic (f z) hz
    let g := (f.comp (w.eqn.pull f).code.kernel.subtype).codRestrict w.eqn.code.kernel
      (fun u => u.property)
    refine ⟨Q.pull g,?_⟩
    intro u
    rw [map_add]
    exact hQ (g u)

variable (H : AddSubgroup A) [DecidablePred (· ∈ H)]
  (a : A) (c : K) (Q : Phase H K)

def table (z : A) : K := if h : z-a ∈ H then c * Q.val ⟨_,h⟩ else 0

theorem table_on {z : A} (h : z-a ∈ H) :
    table H a c Q z = c * Q.val ⟨z-a,h⟩ := by
  simp only [table,h,↓reduceDIte]

variable [Fintype A] (hb : Fintype.card A ≤ b) (hc : c ≠ 0)

/-- A single scalar and a phase at one origin specify the whole local weight. -/
def coset : Weight A K b where
  eqn := Equation.coset H hb a
  val := table H a c Q
  support z := by
    rw [Equation.coset_holds]
    by_cases h : z-a ∈ H
    · rw [table_on _ _ _ _ h]
      exact iff_of_true (mul_ne_zero hc (Q.nz _)) h
    · simp only [table,h,↓reduceDIte,ne_eq,not_true_eq_false]
  quadratic := by
    intro z hz
    have h := (Equation.coset_holds H hb a z).mp hz
    let u : H := ⟨z-a,h⟩
    refine ⟨Q.translateBy u,?_⟩
    intro y
    change ↥H at y
    have hy : z+y-a ∈ H := by
      rw [show z+y-a = (z-a)+y by abel]
      exact H.add_mem h y.property
    have he : (⟨z+y-a,hy⟩ : H) = u+y := Subtype.ext (by change z+y-a = (z-a)+y; abel)
    rw [table_on H a c Q hy,table_on H a c Q h,he,Q.translateBy_val,mul_assoc]

end Weight

namespace Product

variable {n d : ℕ} {D : Fin n → Type} [∀ i, AddCommGroup (D i)]
  (letters : ∀ i, List (D i)) (full : ∀ i x, x ∈ letters i)

def generators : List (∀ i, D i) :=
  (List.finRange n).flatMap fun i => (letters i).map (Pi.single i)

include full in
theorem spans : Spans (generators letters) := by
  intro P hz hgen hadd z
  rw [← Finset.univ_sum_single z]
  apply Finset.sum_induction _ P hadd hz
  intro i _
  exact hgen _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨z i,full i _,rfl⟩⟩)

theorem length (hd : ∀ i, (letters i).length ≤ d) :
    (generators letters).length ≤ n * d := by
  simp only [generators,List.length_flatMap,List.length_map]
  have h := List.sum_le_length_nsmul ((List.finRange n).map fun i => (letters i).length) d
    (by intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact hd i)
  simpa only [List.length_map,List.length_finRange,smul_eq_mul] using h

variable [∀ i, Fintype (D i)] (hd : ∀ i, Fintype.card (D i) ≤ d)

include hd in
theorem annihilate (z : ∀ i, D i) : d.factorial • z = 0 := by
  funext i
  obtain ⟨k,hk⟩ := Nat.dvd_factorial Fintype.card_pos (hd i)
  rw [Pi.smul_apply,hk,mul_nsmul,card_nsmul_eq_zero,smul_zero,Pi.zero_apply]

omit [∀ i, AddCommGroup (D i)] in
theorem order : (∏ i, Fintype.card (D i)) = Nat.card (∀ i, D i) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]

omit [∀ i, AddCommGroup (D i)] in
include hd in
theorem order_bound : (∏ i, Fintype.card (D i)) ≤ d^n := by
  have h : (∏ i, Fintype.card (D i)) ≤ ∏ _ : Fin n, d := Finset.prod_le_prod (fun i _ => hd i)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

variable [DecidableEq K] (L : List (Weight (∀ i, D i) K b))

def evaluate : K :=
  Weight.evaluate L (Nat.factorial_pos d) (annihilate hd) (generators letters)
    (spans letters full) order

theorem evaluate_correct :
    evaluate letters full hd L = ∑ z, Weight.product L z :=
  Weight.evaluate_correct L (Nat.factorial_pos d) (annihilate hd) (generators letters)
    (spans letters full) order

end Product

end Holant.Quadratic

