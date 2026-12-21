import Holant.Regular
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Irreducible pieces of an arbitrary supply of points. We use the height
of the prime ideal of equations to choose a maximal piece, and the ascending
chain condition to obtain finite decompositions. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

open MvPolynomial

variable {X I : Type} (p : X → I → ℂ)

def equations (S : Set X) : Ideal (MvPolynomial I ℂ) where
  carrier := {P | ∀ g ∈ S, eval (p g) P = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {a b} ha hb g hg => by rw [map_add,ha g hg,hb g hg,add_zero]
  smul_mem' := fun a _ hb g hg => by rw [smul_eq_mul,map_mul,hb g hg,mul_zero]

theorem equations_iff {S : Set X} {P : MvPolynomial I ℂ} :
    P ∈ equations p S ↔ ∀ g ∈ S, eval (p g) P = 0 := Iff.rfl

theorem eqs_ne_top {S : Set X} (h : S.Nonempty) : equations p S ≠ ⊤ := by
  obtain ⟨x,hx⟩ := h
  intro he
  have hx' : (1 : MvPolynomial I ℂ) ∈ equations p S := he.symm ▸ Submodule.mem_top
  exact one_ne_zero ((map_one (eval (p x))).symm.trans (hx' x hx))

theorem prime_nonempty {S : Set X} (h : (equations p S).IsPrime) : S.Nonempty := by
  by_contra! he
  apply h.ne_top
  exact top_unique fun _ _ x hx => by rw [he] at hx; cases hx

theorem eqs_singleton (x : X) : (equations p {x}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨eqs_ne_top _ (Set.singleton_nonempty _),fun {f g} h => ?_⟩
  simpa only [equations_iff, Set.mem_singleton_iff,forall_eq,map_mul,mul_eq_zero] using h

theorem eqs_anti {S T : Set X} (h : S ⊆ T) : equations p T ≤ equations p S :=
  fun _ hf x hx => hf x (h hx)

theorem eqs_le_iff {S T : Set X} :
    equations p T ≤ equations p S ↔ ∀ x ∈ S, p x ∈ hull (p '' T) := by
  constructor
  · intro h x hx f hf
    exact h (show f ∈ equations p T from fun y hy => hf _ ⟨y,hy,rfl⟩) x hx
  · intro h f hf x hx
    exact h x hx f (by rintro _ ⟨y,hy,rfl⟩; exact hf y hy)

theorem eqs_inter {S : Set X} {f : MvPolynomial I ℂ} (h : f ∉ equations p S) :
    equations p S < equations p {x ∈ S | eval (p x) f = 0} :=
  lt_of_le_not_ge (eqs_anti _ (fun _ hx => hx.1)) fun he =>
    h (he (show f ∈ equations p _ from fun _ hx => hx.2))

variable [Fintype I]

theorem finite_pieces (S : Set X) :
    ∃ t : Finset (Set X), (∀ T ∈ t, T ⊆ S ∧ (equations p T).IsPrime) ∧
      ∀ x ∈ S, ∃ T ∈ t, x ∈ T := by
  classical
  induction S using (InvImage.wf (equations p) wellFounded_gt).induction with
  | h S ih =>
    by_cases hn : S.Nonempty
    · by_cases hp : (equations p S).IsPrime
      · exact ⟨{S},by simpa using hp,fun x hx => ⟨S,Finset.mem_singleton_self _,hx⟩⟩
      rw [Ideal.isPrime_iff, and_iff_right (eqs_ne_top p hn)] at hp
      push Not at hp
      obtain ⟨f,g,hfg,hf,hg⟩ := hp
      obtain ⟨s,hs,cs⟩ := ih _ (eqs_inter p hf)
      obtain ⟨t,ht,ct⟩ := ih _ (eqs_inter p hg)
      refine ⟨s ∪ t,fun T h => ?_,fun x hx => ?_⟩
      · rcases Finset.mem_union.mp h with h | h
        · exact ⟨fun y hy => ((hs T h).1 hy).1,(hs T h).2⟩
        · exact ⟨fun y hy => ((ht T h).1 hy).1,(ht T h).2⟩
      · have e := hfg x hx
        rw [map_mul,mul_eq_zero] at e
        rcases e with e | e
        · obtain ⟨T,hT,hxT⟩ := cs x ⟨hx,e⟩
          exact ⟨T,Finset.mem_union_left _ hT,hxT⟩
        · obtain ⟨T,hT,hxT⟩ := ct x ⟨hx,e⟩
          exact ⟨T,Finset.mem_union_right _ hT,hxT⟩
    · exact ⟨∅,by simp,fun x hx => (hn ⟨x,hx⟩).elim⟩

omit [Fintype I] in
theorem inside_piece {S : Set X} (hp : (equations p S).IsPrime)
    (t : Finset (Set X)) (ht : ∀ x ∈ S, ∃ T ∈ t, x ∈ T) :
    ∃ T ∈ t, equations p T ≤ equations p S := by
  classical
  by_contra! h
  have hf (T : t) : ∃ f ∈ equations p (T : Set X), f ∉ equations p S :=
    Set.not_subset.mp (h T T.property)
  choose f hf1 hf2 using hf
  have hm : (∏ T : t, f T) ∈ equations p S := by
    intro x hx
    obtain ⟨T,hT,hxT⟩ := ht x hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨T,hT⟩ : t)) (hf1 _ x hxT)
  obtain ⟨i,_,hi⟩ := hp.prod_mem_iff.mp hm
  exact hf2 i hi

theorem maximal_piece (P : Set X → Prop) (hex : ∃ S, P S ∧ (equations p S).IsPrime) :
    ∃ S, P S ∧ (equations p S).IsPrime ∧
      ∀ T, P T → (equations p T).IsPrime → equations p T ≤ equations p S →
        equations p S ≤ equations p T := by
  let H : Set ENat := {n | ∃ S, P S ∧ (equations p S).IsPrime ∧ (equations p S).height = n}
  have hn : H.Nonempty := by
    obtain ⟨S,hs,h⟩ := hex
    exact ⟨_,S,hs,h,rfl⟩
  obtain ⟨S,hs,h,e⟩ := (show ∃ S, P S ∧ (equations p S).IsPrime ∧
    (equations p S).height = wellFounded_lt.min H hn from wellFounded_lt.min_mem H hn)
  refine ⟨S,hs,h,fun T ht hp he => ?_⟩
  by_contra hm
  have hl := Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge he hm)
  rw [e] at hl
  exact wellFounded_lt.not_lt_min H (show (equations p T).height ∈ H from ⟨T,ht,hp,rfl⟩) hl

end Holant.Interpolation
