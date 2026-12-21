import Framework.Half
import Framework.Unipotent
import Framework.Rows
import Framework.Projector

/-! The infinite row at an arbitrary cut. Membership in the interpolated
cone is accompanied by a bound on ordinary chain queries. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework
open Matrix Holant.Interpolation Module

variable {D : Type} [Fintype D] [DecidableEq D]
variable {T : Matrix D D ℂ}

theorem chain_sample (T : Matrix D D ℂ) (r : ℕ) :
    ∃ s : Finset (List Unit), s.card ≤ Chain.bound D r ∧
      (∀ i ∈ s, i.length ≤ Chain.bound D r) ∧
      ∀ P : Matrix D D ℂ, tab P ∈ cone (Set.range fun k : ℕ => tab (T^k)) →
        ∃ c : s → ℂ, ∀ L : Dual ℂ ((Fin r → D × D) → ℂ),
          L (power r (tab P)) = ∑ i : s, c i * L (power r (tab (T^i.val.length))) := by
  obtain ⟨s,e,l,v⟩ := Interpolate.short_sample (fun _ : Unit => liftLeft D T) (tab (T^0)) r
  refine ⟨s,e,l,fun P hP => ?_⟩
  have hh : tab P ∈ cone (Set.range (run (fun _ : Unit => liftLeft D T) (tab (T^0)))) := by
    refine cone_mono ?_ hP
    rintro _ ⟨k,rfl⟩
    exact subset_cone _ ⟨List.replicate k (),by rw [Chain.chain_word,List.length_replicate,Nat.add_zero]⟩
  obtain ⟨c,hc⟩ := v _ hh
  exact ⟨c,fun L => by simpa only [Chain.chain_word,Nat.add_zero] using hc L⟩

variable [Nonempty D]

/-- Infinite projective order yields a nonzero operator of at most half
rank. It is idempotent or square-zero. -/
theorem infinite_descent (unit : IsUnit T) (o : ¬ Projective.FiniteOrder T) :
    ∃ P : Matrix D D ℂ, (P*P=P ∨ P*P=0) ∧ 0 < P.rank ∧ 2*P.rank ≤ Fintype.card D ∧
      tab P ∈ cone (Set.range fun k : ℕ => tab (T^k)) := by
  by_cases h : Spectral.Periodic T
  · obtain ⟨n,c,N,a,_,_,e,ha,nz,z⟩ := Unipotent.reduce unit h o
    have sq : N^a*N^a=0 := by rw [← pow_add]; exact pow_eq_zero_of_le (by omega) z
    have bd := rank_add_rank_le_card_of_mul_eq_zero sq
    have ne : 0 < (N^a).rank := Nat.pos_of_ne_zero fun h0 => nz ((Rank.zero_iff _).mp h0)
    refine ⟨N^a,.inr sq,ne,by omega,cone_mono ?_ (Unipotent.extract N z)⟩
    rintro _ ⟨j,rfl⟩
    change tab ((N+1)^j) ∈ _
    rw [← e,smul_pow,← pow_mul]
    exact cone_smul (subset_cone _ (Set.mem_range_self (n*j))) (c^j)
  · obtain ⟨P,i,p,b,e⟩ := Face.small unit h
    exact ⟨P,.inl i,p,b,e⟩

theorem Rows.infinite_iff_small (S : Submonoid (Matrix D D ℂ)) (K : Type*)
    [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]
    (coeff : ∀ A ∈ S, Torsion.Defined K A) :
    (directions S).Infinite ↔ ∃ P ∈ boundary S, 0 < P.rank ∧ 2*P.rank ≤ Fintype.card D ∧
      (P*P=P ∨ P*P=0) := by
  constructor
  · intro inf
    obtain ⟨T,m,u,o⟩ := (infinite_test S K coeff).mp inf
    obtain ⟨P,t,p,b,h⟩ := infinite_descent u o
    refine ⟨P,?_,p,b,t⟩
    refine cone_mono ?_ h
    rintro _ ⟨k,rfl⟩
    exact include_unit ((units S).pow_mem ⟨m,u⟩ k)
  · rintro ⟨P,hP,p,b,_⟩ fin
    apply singular_outside fin (fun h => p.ne' ((Rank.zero_iff _).mpr h)) _ hP
    by_contra hn
    have := rank_of_det_ne_zero hn
    omega

theorem Cut.infinite_iff_small (F : Alphabet D) (ι : Type) [Fintype ι]
    [DecidableEq ι] :
    (Rows.directions (transfers F ι)).Infinite ↔
      ∃ P ∈ Rows.boundary (transfers F ι), 0 < P.rank ∧
        2*P.rank ≤ Fintype.card (ι → D) ∧ (P*P=P ∨ P*P=0) :=
  Rows.infinite_iff_small _ _ (defined F ι)

end Holant.Framework
