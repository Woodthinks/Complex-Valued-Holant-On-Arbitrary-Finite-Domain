import Framework.BoxAlphabet

/-! A nonzero assignment forces a length on each edge. Expanding that edge into ordered coordinates keeps its two endpoints synchronized. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Plans

variable {D I V E : Type} {m : ℕ} {F : Alphabet D} (A : I → Box F m)
abbrev sizes (A : I → Box F m) (i : I) := (A i).arity

variable {l : V → I} (p : Layout (sizes A) l E)

def Compatible (w : E → Fin m) : Prop :=
  ∀ i : Slots (sizes A) l, (A (l i.1)).span i.2=w (p i).1

theorem forced [Fintype V] [DecidableEq D] {z : E → Word D m}
    (k : (wiring p).term (fun i => (A i).entry) z Empty.elim≠0) :
    Compatible A p (fun i => (z i).1) := by
  rintro ⟨v,j⟩
  exact ((A (l v)).prescribed (Finset.prod_ne_zero_iff.mp k v (Finset.mem_univ _)) j).symm

theorem unique {w w' : E → Fin m} (h : Compatible A p w) (k : Compatible A p w') : w=w' := by
  funext u
  have t := (h (p.symm (u,false))).symm.trans (k (p.symm (u,false)))
  rwa [Equiv.apply_symm_apply] at t

theorem through {w : E → Fin m} (h : Compatible A p w) [Fintype V] [DecidableEq D]
    {z : E → Word D m} (k : (wiring p).term (fun i => (A i).entry) z Empty.elim≠0) :
    z ∈ Set.range (write w) := by
  have t := unique A p h (forced A p k)
  subst w
  exact ⟨fun i => (z i.1).2 i.2,rfl⟩

def across {i j : Fin m} (k : i=j) : Place i ≃ Place j := finCongr (congrArg (fun u : Fin m => u.val+1) k)

theorem letter {w : E → Fin m} (x : Letters w → D) {i : Fin m} {u : E} (k : i=w u) :
    write w x u=⟨i,fun y => x ⟨u,across k y⟩⟩ := by subst i;rfl

def routes {w : E → Fin m} (h : Compatible A p w) :
    Letters (fun i : Slots (sizes A) l => (A (l i.1)).span i.2) ≃ Letters w × Bool :=
  (Equiv.sigmaCongr (β₂ := fun z => Place (w z.1)) p (fun i => across (h i))).trans
    {toFun := fun z => (⟨z.1.1,z.2⟩,z.1.2)
     invFun := fun z => ⟨(z.1.1,z.2),z.1.2⟩
     left_inv := by intro; rfl
     right_inv := by intro; rfl}

end Holant.Framework.Packing
