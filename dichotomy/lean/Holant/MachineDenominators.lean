import Holant.MachineExact

/-! Clearing denominators in a uniform list of values. The numerator at
position i contains its original numerator and every other denominator.
All products are evaluated in the fixed integral order. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Exact

variable {A K X : Type} [CommRing A] [Field K] {d : ℕ}
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {B : Frame d A} {φ : A →+* K}
variable {n : X → ℕ}

def common (b : Range n → A) (x : X) := ∏ i, b ⟨x,i⟩

def adjusted (a b : Range n → A) (y : Range n) :=
  ∏ j : Fin (n y.1), if j = y.2 then a y else b ⟨y.1,j⟩

theorem common_element {b : Range n → A} (hn : Unary ε ok enc n)
    (hb : Element ε ok (atIndex enc n) B b) :
    Element ε ok enc B (common b) :=
  Element.product (fun x i => b ⟨x,i⟩) hn hb

theorem adjusted_element {a b : Range n → A} (hn : Unary ε ok enc n)
    (ha : Element ε ok (atIndex enc n) B a) (hb : Element ε ok (atIndex enc n) B b) :
    Element ε ok (atIndex enc n) B (adjusted a b) := by
  let m := fun y : Range n => n y.1
  have read := Builds.base (ε := ε) (ok := ok) (atIndex enc n) m
  have i := (Unary.index (ε := ε) (ok := ok) enc n).atBase m
  have j := Unary.index (ε := ε) (ok := ok) (atIndex enc n) m
  have r := (j.eq i).iff (Q := fun z => z.2 = z.1.2) (fun _ => Fin.ext_iff.symm)
  have q := Builds.argument (fun z : Range m => z.1.1) (fun z => z.2)
    ((Builds.base enc n).atBase m) j
  let v := fun (y : Range n) (j : Fin (m y)) => if j = y.2 then a y else b ⟨y.1,j⟩
  have cm : Unary ε ok (atIndex enc n) m := hn.atBase n
  have e₁ : Element ε ok (atIndex (atIndex enc n) m) B (fun z => a z.1) :=
    ha.read Sigma.fst read
  have e₂ : Element ε ok (atIndex (atIndex enc n) m) B (fun z => b ⟨z.1.1,z.2⟩) :=
    hb.read (fun z : Range m => ⟨z.1.1,z.2⟩) q
  have e : Element ε ok (atIndex (atIndex enc n) m) B (fun z => v z.1 z.2) := r.element e₁ e₂
  exact Element.product v cm e

theorem common_ne {b : Range n → A} (h : ∀ y, φ (b y) ≠ 0) (x : X) :
    φ (common b x) ≠ 0 := by
  rw [common,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => h _)

theorem clear {u : Range n → K} (hn : Unary ε ok enc n)
    (h : Exact ε ok (atIndex enc n) B φ u) :
    ∃ a : Range n → A, ∃ b : X → A, Element ε ok (atIndex enc n) B a ∧
      Element ε ok enc B b ∧ (∀ x, φ (b x) ≠ 0) ∧ ∀ y, φ (a y) = φ (b y.1) * u y := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := h
  refine ⟨_,_,adjusted_element hn ha hb,common_element hn hb,common_ne hb₀,?_⟩
  intro y
  have aux (j : Fin (n y.1)) : φ (if j = y.2 then a y else b ⟨y.1,j⟩) =
      φ (b ⟨y.1,j⟩) * (if j = y.2 then u y else 1) := by
    by_cases e : j = y.2
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,hab]
    · simp [e]
  rw [adjusted,common,map_prod,map_prod]
  simp only [aux,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

theorem product (u : (x : X) → Fin (n x) → K) (hn : Unary ε ok enc n)
    (h : Exact ε ok (atIndex enc n) B φ (fun y => u y.1 y.2)) :
    Exact ε ok enc B φ (fun x => ∏ i, u x i) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := h
  refine ⟨_,_,common_element hn ha,common_element hn hb,common_ne hb₀,?_⟩
  intro x
  rw [common,common,map_prod,map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => hab _

theorem sum (u : (x : X) → Fin (n x) → K) (hn : Unary ε ok enc n)
    (h : Exact ε ok (atIndex enc n) B φ (fun y => u y.1 y.2)) :
    Exact ε ok enc B φ (fun x => ∑ i, u x i) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := clear hn h
  refine ⟨_,_,Element.sum (fun x i => a ⟨x,i⟩) hn ha,hb,hb₀,?_⟩
  intro x
  rw [map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => hab _

end Holant.Oracle.Exact
