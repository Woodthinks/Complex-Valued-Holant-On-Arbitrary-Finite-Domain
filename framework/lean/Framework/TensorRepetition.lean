import Framework.ResidueSupport

/-! One-query formulas for arbitrary positive multiplicities on an indexed language. The finite lookup table is fixed for the language. Padding is independent of the requested input inside each residue. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Powers


variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
variable (m : Fin F.count → ℕ) (p : ∀ i, 0<m i)

def witnesses (p : ∀ i, 0<m i) (s : group F m p) : Instance F :=
  Classical.choose (show ∃ H : Instance F,
    residue F m H= -s.val ∧ Holant.partition H≠0 from (group F m p).neg_mem s.property)

theorem opposite (s : group F m p) :
    residue F m (witnesses F m p s)= -s.val ∧ Holant.partition (witnesses F m p s)≠0 :=
  Classical.choose_spec (show ∃ H : Instance F,
    residue F m H= -s.val ∧ Holant.partition H≠0 from (group F m p).neg_mem s.property)

theorem unsupported (G : Instance F) (h : residue F m G ∉ group F m p) :
    Holant.partition G=0 := by
  by_contra k
  exact h ⟨G,rfl,k⟩

theorem padding (s : group F m p) (G : Instance F) (e : residue F m G=s.val) :
    ∃ H : Instance (alphabet F m), H.size ≤ G.size+(witnesses F m p s).size ∧
      Holant.partition G=Holant.partition H / Holant.partition (witnesses F m p s) := by
  let Y := witnesses F m p s
  obtain ⟨a,b⟩ := opposite F m p s
  have k : residue F m (unite G Y)=0 := by rw [sum,e,show residue F m Y= -s.val from a,add_neg_cancel]
  obtain ⟨H,u,v,t⟩ := compress F m (unite G Y) ((zero_iff F m _).mp k)
  refine ⟨H,?_,?_⟩
  · obtain ⟨i,j⟩ := unite_size G Y
    change H.vertices+H.edges ≤ G.vertices+G.edges+(Y.vertices+Y.edges)
    omega
  have z : Holant.partition H=Holant.partition (unite G Y) := congrFun t _
  rw [z,unite_value]
  exact (mul_div_cancel_right₀ _ b).symm

include p in
theorem forward :
    ∃ N : ℕ, ∀ G : Instance F,
      (residue F m G ∉ group F m p → Holant.partition G=0) ∧
      ∀ h : residue F m G ∈ group F m p,
        ∃ H : Instance (alphabet F m), H.size ≤ G.size+N ∧
          Holant.partition G=Holant.partition H /
            Holant.partition (witnesses F m p ⟨residue F m G,h⟩) := by
  let _ := finite F m p
  let _ := Fintype.ofFinite (group F m p)
  let cost := fun s => (witnesses F m p s).size
  refine ⟨Finset.univ.sup cost,fun G => ⟨unsupported F m p G,fun h => ?_⟩⟩
  let s : group F m p := ⟨residue F m G,h⟩
  obtain ⟨H,k,u⟩ := padding F m p s G rfl
  exact ⟨H,k.trans (Nat.add_le_add_left (Finset.le_sup (f := cost) (Finset.mem_univ s)) _),u⟩

theorem backward (H : Instance (alphabet F m)) :
    (expand F m H).size ≤ H.vertices * maxWeight F m + H.edges ∧
      Holant.partition H=Holant.partition (expand F m H) := by
  have s := expand_size F m H
  exact ⟨Nat.add_le_add s.1 s.2.le,congrFun (expand_eval F m H).symm _⟩

def doubled (J : Finset (Fin F.count)) (i : Fin F.count) := if i ∈ J then 2 else 1

omit [Fintype D] [DecidableEq D] in
theorem positive (J : Finset (Fin F.count)) : ∀ i, 0<doubled F J i := by
  intro i
  unfold doubled
  split <;> decide

theorem square (J : Finset (Fin F.count)) :
    ∃ N : ℕ, ∀ G : Instance F,
      (residue F (doubled F J) G ∉ group F _ (positive F J) → Holant.partition G=0) ∧
      ∀ h : residue F (doubled F J) G ∈ group F _ (positive F J),
        ∃ H : Instance (alphabet F (doubled F J)), H.size ≤ G.size+N ∧
          Holant.partition G=Holant.partition H /
            Holant.partition (witnesses F _ (positive F J) ⟨_,h⟩) :=
  forward F _ (positive F J)

end Holant.Framework.Powers
