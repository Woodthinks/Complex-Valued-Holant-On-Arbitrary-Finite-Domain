import Holant.ClassicalCommutator
import Mathlib.GroupTheory.Exponent

/-!
# Complementary isotropic subgroups

Choose a pair x,y with maximal commutator order. Every value in their
individual character rows is a power of that commutator. This splits off
the two cyclic directions and permits induction on their common orthogonal
kernel. The construction uses only additive group operations and characters.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Quadratic

variable {G : Type} [AddCommGroup G]

structure Alternating (P : Characters G G ℂ) : Prop where
  diag : ∀ x, P.val x x = 1
  flip : ∀ x y, P.val x y * P.val y x = 1

def Isotropic (P : Characters G G ℂ) (H : AddSubgroup G) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, P.val x y = 1

structure Planes (P : Characters G G ℂ) where
  L : AddSubgroup G
  T : AddSubgroup G
  left : Isotropic P L
  right : Isotropic P T
  span : ∀ z, ∃ l ∈ L, ∃ t ∈ T, l+t = z

namespace Alternating

variable {P : Characters G G ℂ} (h : Alternating P)

include h in
theorem flip_one {x y : G} (he : P.val x y = 1) : P.val y x = 1 := by
  have ht := h.flip x y
  rwa [he,one_mul] at ht

def perp (P : Characters G G ℂ) (x : G) : AddSubgroup G where
  carrier := {y | P.val x y = 1}
  zero_mem' := P.zero x
  add_mem' := by intro y z hy hz; change P.val x (y+z) = 1; rw [P.add,show P.val x y = 1 from hy,
    show P.val x z = 1 from hz,one_mul]
  neg_mem' := by intro y hy; change P.val x (-y) = 1; rw [P.neg,show P.val x y = 1 from hy,inv_one]

theorem nsmul (P : Characters G G ℂ) (x y : G) (n : ℕ) :
    P.val x (n • y) = P.val x y ^ n := by
  induction n with
  | zero => rw [zero_smul,P.zero,pow_zero]
  | succ n ih => rw [succ_nsmul,P.add,ih,pow_succ]

theorem nsmul_left (P : Characters G G ℂ) (x y : G) (n : ℕ) :
    P.val (n • x) y = P.val x y ^ n := by
  induction n with
  | zero => rw [zero_smul,P.zero_left,pow_zero]
  | succ n ih => rw [succ_nsmul,P.left,ih,pow_succ]

include h in
theorem enlarge {A : AddSubgroup G} (ha : Isotropic P A) {x : G} (hx : A ≤ perp P x) :
    Isotropic P (A ⊔ AddSubgroup.zmultiples x) := by
  have hx' : AddSubgroup.zmultiples x ≤ perp P x :=
    AddSubgroup.zmultiples_le.mpr (h.diag x)
  intro z hz w hw
  have hz' : P.val x z = 1 := show z ∈ perp P x from (sup_le hx hx') hz
  have hz'' : A ≤ perp P z := by
    intro a hat
    have ha' : A ≤ perp P a := fun t ht => ha a hat t ht
    have hx'' : AddSubgroup.zmultiples x ≤ perp P a :=
      AddSubgroup.zmultiples_le.mpr (h.flip_one (hx hat))
    exact h.flip_one (show P.val a z = 1 from (sup_le ha' hx'') hz)
  exact (sup_le hz'' (AddSubgroup.zmultiples_le.mpr (h.flip_one hz'))) hw

variable [Fintype G]

theorem order_pos (P : Characters G G ℂ) (x y : G) : 0 < orderOf (P.val x y) := by
  apply Nat.pos_of_dvd_of_pos _ (show 0 < Fintype.card G from Fintype.card_pos)
  apply orderOf_dvd_of_pow_eq_one
  rw [← nsmul,card_nsmul_eq_zero,P.zero]

/-- In a finite row, maximal order implies divisibility of all the orders. -/
private theorem maximal_power {a c : ℂ}
    (hm : ∀ i j : ℕ, orderOf (a^i * c^j) ≤ orderOf a)
    (ha : 0 < orderOf a) (hc : 0 < orderOf c) :
    ∃ n : ℕ, a^n = c := by
  obtain ⟨z,hz,ho⟩ := (Commute.all a c).exists_orderOf_eq_lcm ℂ
  obtain ⟨i,j,rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hz
  have he : Nat.lcm (orderOf a) (orderOf c) = orderOf a :=
    le_antisymm (ho ▸ hm i j) (Nat.le_of_dvd (Nat.lcm_pos ha hc) (Nat.dvd_lcm_left _ _))
  have hd : orderOf c ∣ orderOf a := he ▸ Nat.dvd_lcm_right _ _
  let hn : NeZero (orderOf a) := ⟨ha.ne'⟩
  obtain ⟨n,_,heq⟩ := (IsPrimitiveRoot.orderOf a).eq_pow_of_pow_eq_one
    (orderOf_dvd_iff_pow_eq_one.mp hd)
  exact ⟨n,heq⟩

def Maximal (P : Characters G G ℂ) (x y : G) :=
  ∀ z t, orderOf (P.val z t) ≤ orderOf (P.val x y)

def common (P : Characters G G ℂ) (x y : G) := perp P x ⊓ perp P y

include h in
theorem decompose {x y : G} (hm : Maximal P x y) (z : G) :
    ∃ (m n : ℕ) (a : common P x y), m • x + n • y + a.val = z := by
  obtain ⟨n,hn⟩ := maximal_power (a := P.val x y) (c := P.val x z)
    (by intro i j; rw [← nsmul,← nsmul,← P.add]; exact hm _ _)
    (order_pos P x y) (order_pos P x z)
  obtain ⟨m,hk⟩ := maximal_power (a := P.val x y) (c := P.val z y)
    (by intro i j; rw [← nsmul_left,← nsmul_left,← P.left]; exact hm _ _)
    (order_pos P x y) (order_pos P z y)
  let w := m • x + n • y
  have h1 : P.val x w = P.val x z := by
    unfold w
    rw [P.add,nsmul,nsmul,h.diag,one_pow,one_mul,hn]
  have h2 : P.val w y = P.val z y := by
    unfold w
    rw [P.left,nsmul_left,nsmul_left,h.diag y,one_pow,mul_one,hk]
  have h3 : z-w ∈ common P x y := by
    constructor
    · change P.val x (z-w) = 1
      rw [P.sub,h1,div_self (P.nz _ _)]
    · apply h.flip_one
      apply mul_right_cancel₀ (P.nz w y)
      rw [← P.left,sub_add_cancel,one_mul,h2]
  exact ⟨m,n,⟨z-w,h3⟩,add_sub_cancel _ _⟩

include h in
def restrict {x y : G} (hm : Maximal P x y) :
    Characters (common P x y) (common P x y) ℂ where
  val i j := P.val i j
  nz i j := P.nz _ _
  add i j k := P.add _ _ _
  left i j k := P.left _ _ _
  separates := by
    intro z hz
    obtain ⟨b,hb⟩ := P.separates z.val (fun he => hz (Subtype.ext he))
    obtain ⟨m,n,a,ha⟩ := h.decompose hm b
    refine ⟨a,?_⟩
    rw [←ha,P.left,P.left,nsmul_left,nsmul_left,show P.val x z = 1 from z.property.1,
      show P.val y z = 1 from z.property.2,one_pow,one_pow,one_mul,one_mul] at hb
    exact hb

theorem restrict_alt {x y : G} (hm : Maximal P x y) : Alternating (h.restrict hm) :=
  ⟨fun z => h.diag z,fun z t => h.flip z t⟩

private theorem extend {x y : G} (hm : Maximal P x y) (M : Planes (h.restrict hm)) :
    Nonempty (Planes P) := by
  let H := common P x y
  let A := M.L.map H.subtype
  let B := M.T.map H.subtype
  have ha : Isotropic P A := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    exact M.left s hs t ht
  have hb : Isotropic P B := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    exact M.right s hs t ht
  have hax : A ≤ perp P x := by
    rintro _ ⟨s,_,rfl⟩
    exact s.property.1
  have hby : B ≤ perp P y := by
    rintro _ ⟨s,_,rfl⟩
    exact s.property.2
  refine ⟨⟨_,_,h.enlarge ha hax,h.enlarge hb hby,?_⟩⟩
  intro z
  obtain ⟨m,n,a,ha'⟩ := h.decompose hm z
  obtain ⟨l,hl,t,ht,ha''⟩ := M.span a
  refine ⟨l.val + m • x,AddSubgroup.mem_sup.mpr ⟨l.val,⟨l,hl,rfl⟩,m • x,
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) m,rfl⟩,t.val+n • y,
    AddSubgroup.mem_sup.mpr ⟨t.val,⟨t,ht,rfl⟩,n • y,
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples y) n,rfl⟩,?_⟩
  rw [← ha',← ha'']
  change _ = m • x + n • y + (l.val+t.val)
  abel

private theorem bounded (k : ℕ) : ∀ {V : Type} [AddCommGroup V] [Fintype V]
    (Q : Characters V V ℂ), Alternating Q → Fintype.card V < k → Nonempty (Planes Q) := by
  classical
  induction k with
  | zero =>
    intro V _ _ Q _ hc
    exact False.elim (Nat.not_lt_zero _ hc)
  | succ k ih =>
    intro V _ _ Q hQ hc
    obtain ⟨⟨x,y⟩,_,he⟩ := Finset.exists_max_image Finset.univ
      (fun p : V × V => orderOf (Q.val p.1 p.2)) Finset.univ_nonempty
    have hm : Maximal Q x y := fun z t => he (z,t) (Finset.mem_univ _)
    by_cases hxy : Q.val x y = 1
    · have ht : Isotropic Q ⊤ := by
        intro z _ t _
        have hl := hm z t
        rw [hxy,orderOf_one] at hl
        exact orderOf_eq_one_iff.mp (le_antisymm hl (order_pos Q z t))
      exact ⟨⟨⊤,⊤,ht,ht,fun z => ⟨z,trivial,0,trivial,add_zero z⟩⟩⟩
    · have hy : y ∉ common Q x y := fun h' => hxy h'.1
      have hlt : Fintype.card (common Q x y) < Fintype.card V :=
        Fintype.card_subtype_lt (p := fun z => z ∈ common Q x y) hy
      obtain ⟨M⟩ := ih (hQ.restrict hm) (hQ.restrict_alt hm) (by omega)
      exact hQ.extend hm M

include h in
theorem split : Nonempty (Planes P) := bounded _ P h (Nat.lt_succ_self _)

end Alternating

namespace Planes

variable {P : Characters G G ℂ} (M : Planes P)

def chars : Characters M.T M.L ℂ where
  val l t := P.val l t
  nz l t := P.nz _ _
  add l t v := P.add _ _ _
  left l k t := P.left _ _ _
  separates := by
    intro t ht
    obtain ⟨b,hb⟩ := P.separates t (fun he => ht (Subtype.ext he))
    obtain ⟨x,hx,y,hy,rfl⟩ := M.span b
    rw [P.left,M.right y hy t t.property,mul_one] at hb
    exact ⟨⟨x,hx⟩,hb⟩

end Planes

namespace Projective

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] (T : Projective X G)

theorem alt : Alternating T.chars := ⟨T.alternating,T.reciprocal⟩

def planes := Classical.choice T.alt.split

end Projective

end Holant.Pauli

