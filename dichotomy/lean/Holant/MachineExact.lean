import Holant.MachineTransform

/-!
# Exact field computation

An element is presented by a numerator and a nonzero denominator in a
fixed finite free order. Neither is required to be reduced. This avoids
normalization at every multiplication. Integer-valued answers are read
by comparing norms in the order, with exact divisibility guaranteed by
the underlying equation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {A K X : Type} [CommRing A] [Field K] {d : ℕ}
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {B : Frame d A} {φ : A →+* K}

/-- A fixed representable field constant. -/
def Fractional (φ : A →+* K) (z : K) : Prop :=
  ∃ a b : A, φ b ≠ 0 ∧ φ a = φ b * z

/-- A polynomial-time presentation of a field-valued function. -/
def Exact (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (B : Frame d A)
    (φ : A →+* K) (f : X → K) : Prop :=
  ∃ a b : X → A, Element ε ok enc B a ∧ Element ε ok enc B b ∧
    (∀ x, φ (b x) ≠ 0) ∧ ∀ x, φ (a x) = φ (b x) * f x

namespace Exact
variable {f g : X → K}

theorem cong (h : Exact ε ok enc B φ f) (e : ∀ x, f x = g x) :
    Exact ε ok enc B φ g := funext e ▸ h

theorem read {Y : Type} {code : Y → Word} (h : Exact ε ok enc B φ f)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Exact ε ok code B φ (fun y => f (a y)) := by
  obtain ⟨p,q,hp,hq,z,e⟩ := h
  exact ⟨_,_,hp.read a ha,hq.read a ha,fun _ => z _,fun _ => e _⟩

theorem constant (enc : X → Word) (B : Frame d A) {c : K} (h : Fractional φ c) :
    Exact ε ok enc B φ (fun _ => c) := by
  obtain ⟨p,q,z,e⟩ := h
  exact ⟨_,_,.const _ _ p,.const _ _ q,fun _ => z,fun _ => e⟩

theorem image {a : X → A} (φ : A →+* K) (ha : Element ε ok enc B a) :
    Exact ε ok enc B φ (fun x => φ (a x)) :=
  ⟨_,_,ha,.const _ _ 1,fun _ => by simp,fun _ => by simp⟩

theorem natural {n : X → ℕ} (B : Frame d A) (φ : A →+* K) (h : Binary ε ok enc n) :
    Exact ε ok enc B φ (fun x => (n x : K)) :=
  (image φ (h.cast B)).cong (fun _ => by simp)

theorem ofInt {n : X → ℤ} (B : Frame d A) (φ : A →+* K) (h : Signed ε ok enc n) :
    Exact ε ok enc B φ (fun x => (n x : K)) :=
  (image φ ((Element.const enc B 1).int_smul h)).cong (fun _ => by simp)

theorem nat (enc : X → Word) (B : Frame d A) (φ : A →+* K) (n : ℕ) :
    Exact ε ok enc B φ (fun _ => (n : K)) := natural B φ (.const _ n)

theorem one (enc : X → Word) (B : Frame d A) (φ : A →+* K) :
    Exact ε ok enc B φ (fun _ => 1) := (nat enc B φ 1).cong (fun _ => by simp)

theorem zero (enc : X → Word) (B : Frame d A) (φ : A →+* K) :
    Exact ε ok enc B φ (fun _ => 0) := (nat enc B φ 0).cong (fun _ => by simp)

theorem mul (h : Exact ε ok enc B φ f) (g' : Exact ε ok enc B φ g) :
    Exact ε ok enc B φ (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := h
  obtain ⟨c,d,hc,hd,hd₀,hcd⟩ := g'
  refine ⟨_,_,ha.mul hc,hb.mul hd,fun x => ?_,fun x => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (hb₀ _) (hd₀ _)
  · rw [map_mul,map_mul,hab,hcd]
    ring

theorem add (h : Exact ε ok enc B φ f) (g' : Exact ε ok enc B φ g) :
    Exact ε ok enc B φ (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := h
  obtain ⟨c,d,hc,hd,hd₀,hcd⟩ := g'
  refine ⟨_,_,(ha.mul hd).add (hb.mul hc),hb.mul hd,fun x => ?_,fun x => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (hb₀ _) (hd₀ _)
  · simp only [map_add,map_mul,hab,hcd]
    ring

theorem neg (h : Exact ε ok enc B φ f) : Exact ε ok enc B φ (fun x => -f x) := by
  obtain ⟨_,_,ha,hb,hb₀,hab⟩ := h
  exact ⟨_,_,ha.neg,hb,hb₀,fun x => by rw [map_neg,hab,mul_neg]⟩

theorem sub (h : Exact ε ok enc B φ f) (g' : Exact ε ok enc B φ g) :
    Exact ε ok enc B φ (fun x => f x - g x) :=
  (h.add g'.neg).cong (fun _ => (sub_eq_add_neg _ _).symm)

theorem inv (h : Exact ε ok enc B φ f) (h₀ : ∀ x, f x ≠ 0) :
    Exact ε ok enc B φ (fun x => (f x)⁻¹) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := h
  refine ⟨_,_,hb,ha,fun x => ?_,fun x => ?_⟩
  · rw [hab]
    exact mul_ne_zero (hb₀ _) (h₀ _)
  · rw [hab,mul_assoc,mul_inv_cancel₀ (h₀ _),mul_one]

theorem div (h : Exact ε ok enc B φ f) (g' : Exact ε ok enc B φ g) (hz : ∀ x, g x ≠ 0) :
    Exact ε ok enc B φ (fun x => f x / g x) :=
  (h.mul (g'.inv hz)).cong (fun _ => (div_eq_mul_inv _ _).symm)

theorem pow {n : X → ℕ} (h : Exact ε ok enc B φ f) (hn : Unary ε ok enc n) :
    Exact ε ok enc B φ (fun x => f x ^ n x) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := h
  exact ⟨_,_,ha.pow hn,hb.pow hn,fun x => by rw [map_pow]; exact pow_ne_zero _ (hb₀ _),
    fun x => by rw [map_pow,map_pow,hab,mul_pow]⟩

theorem isZero (h : Exact ε ok enc B φ f) (inj : Function.Injective φ) :
    Known ε ok enc (fun x => f x = 0) := by
  obtain ⟨a,b,ha,_,hb₀,hab⟩ := h
  apply ha.zero.iff
  intro x
  rw [← inj.eq_iff,map_zero,hab,mul_eq_zero]
  exact or_iff_right (hb₀ _)

theorem eq (h : Exact ε ok enc B φ f) (g' : Exact ε ok enc B φ g) (inj : Function.Injective φ) :
    Known ε ok enc (fun x => f x = g x) :=
  ((h.sub g').isZero inj).iff (fun _ => sub_eq_zero)

theorem extract {k : X → ℕ} (h : Exact ε ok enc B φ (fun x => (k x : K)))
    (inj : Function.Injective φ) : Binary ε ok enc k := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := h
  apply ha.quotient hb
  · intro x
    apply inj
    rw [hab,nsmul_eq_mul,map_mul,map_natCast,mul_comm]
  · intro x e
    exact hb₀ x (by rw [e,map_zero])

variable {I : Type} [Fintype I]

theorem sum_fixed {u : X → I → K} (h : ∀ i, Exact ε ok enc B φ (fun x => u x i)) :
    Exact ε ok enc B φ (fun x => ∑ i, u x i) := by
  classical
  suffices e : ∀ s : Finset I, Exact ε ok enc B φ (fun x => ∑ i ∈ s, u x i) from e _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using zero (ε := ε) (ok := ok) enc B φ
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem product_fixed {u : X → I → K} (h : ∀ i, Exact ε ok enc B φ (fun x => u x i)) :
    Exact ε ok enc B φ (fun x => ∏ i, u x i) := by
  classical
  suffices e : ∀ s : Finset I, Exact ε ok enc B φ (fun x => ∏ i ∈ s, u x i) from e _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using one (ε := ε) (ok := ok) enc B φ
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end Exact

theorem Known.exactValue {p : X → Prop} [∀ x, Decidable (p x)]
    {f g : X → K} (h : Known ε ok enc p)
    (hf : Exact ε ok enc B φ f) (hg : Exact ε ok enc B φ g) :
    Exact ε ok enc B φ (fun x => if p x then f x else g x) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := hf
  obtain ⟨c,d,hc,hd,hd₀,hcd⟩ := hg
  refine ⟨_,_,h.element ha hc,h.element hb hd,fun x => ?_,fun x => ?_⟩
  · split
    · exact hb₀ x
    · exact hd₀ x
  · dsimp only
    split
    · exact hab x
    · exact hcd x

end Holant.Oracle
