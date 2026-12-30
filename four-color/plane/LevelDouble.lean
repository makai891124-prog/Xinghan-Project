import ThreeMoves

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {g y : V → Hue} {l t : ℕ}

variable [Fintype V]

def levelEqual (R : V → V → Prop) (a c d b : V) (f : V → Hue) (t : ℕ) : Tables V :=
  Finset.univ.filter fun g => MovesAt R a c d b f t g ∧ g a = g b

lemma at_level : g ∈ levelEqual R a c d b f t ↔ MovesAt R a c d b f t g ∧ g a = g b := by
  simp only [levelEqual,Finset.mem_filter,Finset.mem_univ,true_and]

theorem level_grows (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (no : noArrival R a c d b f (t+2)) :
    (levelEqual R a c d b f t).card ≤ siteCount (levelEqual R a c d b f (t+3)) a v := by
  apply Finset.card_le_card_of_injOn (arriveAt R a c d b f u v)
  · intro g t
    obtain ⟨h,e⟩ := at_level.mp t
    obtain ⟨j,s⟩ := three_moves r p w h e no
    exact Finset.mem_filter.mpr ⟨at_level.mpr ⟨j,s.1.trans s.2.symm⟩,s.1⟩
  · intro g h y t q
    obtain ⟨h,e⟩ := at_level.mp h
    obtain ⟨j,s⟩ := at_level.mp t
    exact spread_distinct r p w h e j s no (at_inj R u v a q)

omit [Fintype V] in
lemma few_sites (F : Tables V) (a : V) (d : u ≠ v) :
    siteCount F a u + siteCount F a v ≤ F.card := by
  unfold siteCount
  rw [Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib]
  have q : F.card = ∑ _f ∈ F, (1 : ℕ) := by simp
  rw [q]
  apply Finset.sum_le_sum
  intro g _
  by_cases p : g a = u
  · rw [ite_eq_left p,ite_eq_right (fun e => d (p.symm.trans e))]
  · rw [ite_eq_right p]
    split <;> decide

/-- A further three moves give at least twice as many reachable equal pairs.
    The only way to avoid that growth is to meet a two-colour connection. -/
theorem level_double (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (no : noArrival R a c d b f (t+2)) :
    2 * (levelEqual R a c d b f t).card ≤ (levelEqual R a c d b f (t+3)).card := by
  obtain ⟨u,v,w⟩ := choose_names (adj_tone p r.mid)
  rw [two_mul]
  exact le_trans (Nat.add_le_add (level_grows r p (reverse_names w) no) (level_grows r p w no))
    (few_sites _ _ w.uv)

theorem level_exponential (r : ArcFour R a c d b) (p : Kempe.Proper R f) (k : ℕ)
    (no : noArrival R a c d b f (3*k)) :
    2^k ≤ (levelEqual R a c d b f (3*k+1)).card := by
  induction k with
  | zero =>
    obtain ⟨g,h,e⟩ := equal_first r p (no f .root)
    exact Finset.card_pos.mpr ⟨g,at_level.mpr ⟨h,e⟩⟩
  | succ k ih =>
    have q := ih (no.before (by omega))
    rw [pow_succ',show 3*(k+1)+1 = 3*k+1+3 by omega]
    exact le_trans (Nat.mul_le_mul_left _ q)
      (level_double r p (no.before (by omega)))

end Xinghan.Plane
