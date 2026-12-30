import FullFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {i x : V} {A : Reduction.Graph V}

theorem five_locks (h : FullFive R a c d b i) (k : EndFamily R a c d b m n F) :
    EndLocks R F a b m n := by
  have neq (f) (t : f ∈ F) : m ≠ n := by
    rw [←k.fixC f t,←k.fixD f t]
    exact adj_tone (k.valid _ t) h.arc.mid
  constructor
  · intro f t g
    obtain ⟨v,vm,vn,vi⟩ := Kempe.three_miss m n (f i)
    rcases h.goal _ (k.valid _ t) v with l|l|l|l|l
    · exact vn (l.symm.trans g.1)
    · exact vm (l.symm.trans (k.fixC _ t))
    · exact vn (l.symm.trans (k.fixD _ t))
    · exact vm (l.symm.trans g.2)
    · exact vi l.symm
  · intro f t u um un bu
    exact force_separate (k.valid _ t) h.goal h.first (k.fixC _ t) (k.fixD _ t) bu um un (neq f t).symm
  · intro f t u um un au
    have back (g) (l : Kempe.Proper R g) : usesAll b d c a i g := by
      intro y
      have e := h.goal g l y
      tauto
    exact force_separate (k.valid _ t) back h.last (k.fixD _ t) (k.fixC _ t) au un um (neq f t)
  · intro f t u v w g
    have j := other_fifth (h.goal _ (k.valid _ t)) (k.fixC _ t) (k.fixD _ t) w g
    exact .step (.step (.start (.inl g.1)) h.near (.inr j)) h.far (.inl g.2)

theorem ten_or_zero (h : FullFive R a c d b i) (k : EndFamily R a c d b m n F) :
    ∃ t : ℕ, F.card = 10 * t ∧ (reachBins R F a b).card = 6 * t := by
  by_cases j : F.Nonempty
  · obtain ⟨f,t⟩ := j
    have e := adj_tone (k.valid f t) h.arc.mid
    rw [k.fixC _ t,k.fixD _ t] at e
    obtain ⟨u,v,w⟩ := choose_names e
    have l := five_locks h k
    exact ⟨_,ten_size h.arc k w l,reach_locked h.arc k w l⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp j]
    exact ⟨0,by simp [reachBins]⟩

theorem three_fifths (h : FullFive R a c d b i) (k : atEnds R a c d b F) :
    5 * (reachBins R F a b).card = 3 * F.card := by
  rw [all_slices F c d,all_slices (reachBins R F a b) c d,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have e : middleSlice (reachBins R F a b) c d z =
      reachBins R (middleSlice F c d z) a b := Finset.filter_comm _ _ _
  obtain ⟨t,s,q⟩ := ten_or_zero h (slice_ends k z)
  rw [e,q,s]
  omega

end Xinghan.Plane
