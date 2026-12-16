import Holant.SpecializationGram

/-! A single specialization for all label blocks. The selected block,
the zero cross terms, and both jointly supplied gates are retained. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Channel Channel.Register Rank Filter Matrix
open scoped Kronecker
variable {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype I]

omit [DecidableEq X] in
theorem entry_expand [Fintype Y] (A : Matrix X Y ℂ) (M : Op Y) :
    ∀ᶠ k in along, entry k (expand A M) = expand (entry k A) (entry k M) := by
  filter_upwards [entry_mul A M,entry_mul (A*M) Aᴴ,entry_adj A] with k h g e
  rw [expand,expand,g,h,e]

omit [DecidableEq X] in
theorem entry_isometry [Fintype Y] [DecidableEq Y]
    {A : Matrix X Y ℂ} (h : Aᴴ * A = 1) :
    ∀ᶠ k in along, (entry k A)ᴴ * entry k A = 1 := by
  filter_upwards [entry_adj A,entry_mul Aᴴ A,entry_one (I := Y)] with k a b c
  rw [← a,← b,h,c]

variable {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {F : I → Op X} {A : ∀ i, Matrix X (B i) ℂ} {V : ∀ i, Op (B i × B i)} {U : Op (X × X)}

omit [DecidableEq X] [∀ i, DecidableEq (B i)] in
theorem entry_simultaneous (A : ∀ i, Matrix X (B i) ℂ) (V : ∀ i, Op (B i × B i)) :
    ∀ᶠ k in along, entry k (Register.simultaneous A V) =
      Register.simultaneous (fun i => entry k (A i)) (fun i => entry k (V i)) := by
  filter_upwards [entry_sum (fun i => expand (A i ⊗ₖ A i) (V i)),
    eventually_all.mpr (fun i => entry_expand (A i ⊗ₖ A i) (V i)),
    eventually_all.mpr (fun i => entry_pair (A i) (A i))] with k s e t
  unfold Register.simultaneous
  rw [s]
  exact Finset.sum_congr rfl (fun i _ => by rw [e,t])

theorem entry_synchronized (h : Synchronized F A V U) :
    ∀ᶠ k in along, Synchronized (fun i => entry k (F i)) (fun i => entry k (A i))
      (fun i => entry k (V i)) (entry k U) := by
  filter_upwards [entry_resolution h.sectors,eventually_all.mpr (fun i => entry_isometry (h.isometry i)),
    eventually_all.mpr (fun i => entry_adj (A i)),
    eventually_all.mpr (fun i => entry_mul (A i) (A i)ᴴ),
    eventually_all.mpr (fun i => entry_unit (h.invertible i)),
    eventually_all.mpr (fun i => entry_adj (V i)),entry_simultaneous A V]
    with k hr hi ha hm hu hv he
  exact ⟨hr,hi,fun i => by rw [← ha,← hm,h.image],hu,
    fun i => by rw [Matrix.IsHermitian,← hv,(h.hermitian i).eq],by rw [h.decomposition,he]⟩

variable {R : Submonoid (Op (X × X))}

theorem synchronized_endpoint (h : Common (Carr R)) (g : Obstruction R F) :
    ∃ (J : I → Type) (_ : ∀ i, Fintype (J i)) (_ : ∀ i, DecidableEq (J i))
      (G : I → Op X) (L : ∀ i, Matrix X (J i) ℂ)
      (W : ∀ i, Op (J i × J i)) (T : Op (X × X)),
      Synchronized G L W T ∧ Admitted R (Register.control G G) T ∧
      Alg (Register.control G G) ∧ Alg T ∧ (∀ i, Alg (W i)) ∧ ∃ i, GramObstruction (W i) := by
  obtain ⟨J,hf,hd,L,W,T,hs,ha,i,hi⟩ := g
  obtain ⟨k,s,a,c,b⟩ := ((entry_synchronized hs).and ((entry_admitted h ha).and
    ((entry_control F).and (entry_gram hi)))).exists
  refine ⟨J,hf,hd,_,_,_,_,s,c ▸ a,?_,entry_alg k T,fun i => entry_alg k (W i),i,b⟩
  rw [← c]
  exact entry_alg _ _

end Holant.Specialization
