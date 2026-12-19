import Holant.MachineChartSearch

/-!
# Finite disjunctions of local chart systems

A finite family of systems admits one extension degree. The program
chooses one solvable alternative at each input and produces the
entries of a satisfying assignment in that alternative. Both the
choice and the coordinates are readable by subsequent programs.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {X I : Type} [Fintype I] {enc : X → Word} {ε : Bool} {ok : Answer → Prop}

theorem Known.witness [Nonempty I] (p : X → I → Prop)
    (t : ∀ i, Known ε ok enc (fun x => p x i)) (h : ∀ x, ∃ i, p x i) :
    ∃ a : X → I, Known ε ok enc a ∧ ∀ x, p x (a x) := by
  classical
  have aux (s : Finset I) : ∃ a : X → I, Known ε ok enc a ∧
      ∀ x, (∃ i ∈ s, p x i) → p x (a x) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_,Known.const _ (Classical.arbitrary I),by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a,ha,u⟩ := ih
      refine ⟨_,(t i).conditional (.const _ i) ha,fun x g => ?_⟩
      by_cases hi : p x i
      · simpa only [ite_eq_left hi] using hi
      simp only [ite_eq_right hi]
      apply u
      obtain ⟨j,hj,w⟩ := g
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (fun r => hi (r ▸ w)),w⟩
  obtain ⟨a,ha,t⟩ := aux Finset.univ
  exact ⟨a,ha,fun x => t x (by simpa using h x)⟩

namespace Chart.System
variable {A : Type} {B J : I → Type} (E : ∀ i, System A (B i) (J i))
  [∀ i, Fintype (B i)] [∀ i, Fintype (J i)]
  {K L Ω : X → Type} [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (L x)] [∀ x, Algebra (K x) (Ω x)]

theorem common (K Ω : X → Type) [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] [∀ x, IsAlgClosed (Ω x)] :
    ∃ n : ℕ, 0 < n ∧ ∀ i, (E i).Sufficient K Ω n := by
  choose n hn d using (fun i => (E i).degree K Ω)
  refine ⟨∏ i, n i,Finset.prod_pos (fun i _ => hn i),?_⟩
  intro i x a h L _ _ _ hd
  exact d i x a h L (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) hd)

variable [Nonempty I] {e : Index K} {f : Index L} [∀ x, Fintype (L x)]
  {a : ∀ x, A → K x} {n : ℕ}

def Visible (enc : X → Word) (f : Index L) {B : I → Type} (i : X → I)
    (w : ∀ x, B (i x) → L x) :=
  ∀ j, Read (fun y : {x // i x = j} => enc y.val) (f.pull Subtype.val)
    (fun y (z : B j) => w y.val (y.property.symm ▸ z))

theorem options (d : ∀ i, (E i).Sufficient K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x)) (ha : Read enc e a)
    (h : ∀ x, ∃ i v, (E i).Holds (algebraMap (K x) (Ω x) ∘ a x) v) :
    ∃ (i : X → I) (w : ∀ x, B (i x) → L x),
      Known false (fun _ => True) enc i ∧ Visible enc f i w ∧
      ∀ x, (E (i x)).Holds (algebraMap (K x) (L x) ∘ a x) (w x) := by
  let c := fun x => algebraMap (K x) (L x) ∘ a x
  have hc : Read enc f c := fun t => g.embed id _ (.identity _) (ha t)
  let p := fun x i => ∃ v, (E i).Holds (c x) v
  have hp (x) : ∃ i, p x i := by
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,d i x (a x) hi (L x) (hd x)⟩
  obtain ⟨i,hi,t⟩ := Known.witness p (fun j => (E j).feasible g.field hc) hp
  let Y := fun j => {x // i x = j}
  have each (j) : ∃ w : ∀ y : Y j, B j → L y.val,
      Read (fun y => enc y.val) (f.pull Subtype.val) w ∧
      ∀ y, (E j).Holds (c y.val) (w y) := by
    have orig : Computes (fun y : Y j => enc y.val) (fun y => enc y.val) := .identity _
    apply (E j).select (g.field.read Subtype.val orig) (hc.read Subtype.val orig)
    exact fun y => (show p y.val j from Eq.mp (congrArg (p y.val) y.property) (t y.val))
  choose w hw ok using each
  let z := fun x => w (i x) ⟨x,rfl⟩
  have atj (x : X) (j) (e : i x = j) (u : B j) :
      z x (e.symm ▸ u) = w j ⟨x,e⟩ u := by subst j; rfl
  exact ⟨i,z,hi,fun j u => (hw j u).cong (fun y => (atj y.val _ y.property u).symm),
    fun x => ok (i x) ⟨x,rfl⟩⟩

end Chart.System
end Holant.Oracle
