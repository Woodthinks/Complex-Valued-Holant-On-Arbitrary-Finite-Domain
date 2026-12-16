import Holant.SpecializationGraph
import Holant.RankRule
import Holant.ChannelSelector

/-! Simultaneous specialization of a two-stage selector. The ordinary
multipliers and power words remain fixed over their number field. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Holant.Interpolation Channel.Register Rank Filter Matrix
variable {X : Type} [Fintype X] [DecidableEq X]
variable {R : Submonoid (Mat X)} {A B P : Mat X}

omit [DecidableEq X] in
theorem entry_fixed (h : Alg A) : ∀ᶠ k in along, entry k A = A :=
  entry_eq (U := fun _ => A) (fun i j => fixed (h i j))

omit [DecidableEq X] in
theorem entry_add (A B : Mat X) :
    ∀ᶠ k in along, entry k (A+B) = entry k A + entry k B :=
  entry_eq (fun i j => sub_add (A i j) (B i j))

omit [DecidableEq X] in
theorem entry_neg (A : Mat X) :
    ∀ᶠ k in along, entry k (-A) = -(entry k A) :=
  entry_eq (fun i j => sub_neg (A i j))

theorem entry_through (ht : Through P A) :
    ∀ᶠ k in along, Through (entry k P) (entry k A) := by
  have h := entry_unit (M := corner P A) ht
  unfold corner at h
  rw [sub_eq_add_neg] at h
  filter_upwards [h,entry_mul P A,entry_mul (P*A) P,entry_one (I := X),entry_neg P,
    entry_add 1 (-P),entry_add (P*A*P) (1 + -P)] with k hk a b c d e f
  unfold Through corner
  rwa [f,b,a,e,c,d,← sub_eq_add_neg] at hk

theorem entry_step (h : Common (Carr R)) (ha : A ∈ R) (hs : Step (Carr R) A B) :
    ∀ᶠ k in along, Step (Carr R) A (entry k B) := by
  obtain ⟨l,hl,hm⟩ := hs
  let U := Set.range fun a : ↥(products l) => tab (a.val * A)
  have hu : AlgebraicSet U := by
    rintro _ ⟨⟨M,hM⟩,rfl⟩ ⟨i,j⟩
    exact h.alg _ (R.mul_mem (products_mem hl hM) ha) i j
  exact (cone_sub hu hm).mono fun _ he => ⟨l,hl,he⟩

theorem entry_seen (h : Common (Carr R)) (hc : Seen R A) :
    ∀ᶠ k in along, Seen R (entry k A) := by
  apply entry_cone _ hc
  rintro _ ⟨M,hM,rfl⟩ ⟨i,j⟩
  exact h.alg M hM i j

theorem entry_selectable (h : Common (Carr R)) (hs : Selectable R P) :
    ∀ᶠ k in along, Selectable R (entry k P) := by
  obtain ⟨hp,hn,hc,A,hA,ha,N,hN,M,hM,hl,hr,ht⟩ := hs
  let V := A*P*A
  let B := N*V*M
  filter_upwards [entry_mul P P,entry_ne hn,entry_seen h hc,entry_step h hA ha,
    entry_fixed (h.alg A hA),entry_fixed (h.alg N hN),entry_fixed (h.alg M hM),
    entry_mul A P,entry_mul (A*P) A,entry_mul N V,entry_mul (N*V) M,
    entry_mul P B,entry_mul B P,entry_through ht]
    with k a b c d e f g l m n u y z t
  have v : entry k V = A * entry k P * A := by rw [show V = A*P*A from rfl,m,l,e]
  have w : entry k B = N*(A * entry k P * A)*M := by rw [show B = N*V*M from rfl,u,n,f,g,v]
  refine ⟨by rw [← a,hp],b,c,A,hA,v ▸ d,N,hN,M,hM,?_,?_,?_⟩
  · rw [← w,← y,show P * B = B from hl]
  · rw [← w,← z,show B * P = B from hr]
  · rw [← w]
    exact t

theorem entry_admitted (h : Common (Carr R)) (hs : Admitted R P A) :
    ∀ᶠ k in along, Admitted R (entry k P) (entry k A) := by
  obtain ⟨hp,hl,hr,ht,hc⟩ := hs
  filter_upwards [entry_selectable h hp,entry_mul P A,entry_mul A P,entry_through ht,
    entry_seen h hc] with k p l r t c
  exact ⟨p,by rw [← l,hl],by rw [← r,hr],t,c⟩

end Holant.Specialization
