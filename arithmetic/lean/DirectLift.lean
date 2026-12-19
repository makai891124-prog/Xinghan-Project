import CompositeLift
namespace Xinghan.RoughLift
open Surgery PrimeStep CutRange HardCluster ForkScale Filter Finset
open scoped Classical

/-- Target n is fixed. Only the peak q-n and the new edge to n count. -/
def Direct (a b n q : ℕ) :=
  let r := q-n
  Rough a b q ∧ ¬q.Prime ∧ Live Nat.Prime r ∧
  ¬Edge Nat.Prime r n ∧ Edge (insertOne q) r n ∧ Live (insertOne q) n ∧
  ∃ y, Edge Nat.Prime r y ∧ Route 6 y ∧ 2*y < r ∧
    ¬∃ z, Drop (insertOne q) n z ∧ Drop (insertOne q) y z

theorem direct_bad {a b n q : ℕ} (d : Direct a b n q) :
    Bad a b q ∧ ¬Join (insertOne q) (q-n) := by
  obtain ⟨g,p,_,_,e,_,y,f,_,_,w⟩ := d
  have bad : ¬Join (insertOne q) (q-n) := by
    intro j
    apply w
    apply j _ _ e
    rcases f with k|⟨k,u,v⟩
    · exact .inl k
    exact .inr ⟨k,.inl u,.inl v⟩
  exact ⟨⟨g,p,q-n,Nat.sub_le _ _,bad⟩,bad⟩

theorem direct_hit {a b n q : ℕ} (h : 2 < n) (no : ¬Split n)
    (ex : ¬Live Nat.Prime n) (g : Candidate a b n q)
    (l : Live Nat.Prime (q-n)) (s : Low 2 (q-n)) :
    Direct a b n q := by
  obtain ⟨i,k,p,w⟩ := g
  have eq : q-n+n = q := Nat.sub_add_cancel i
  rw [eq] at w
  have ne : ¬Edge Nat.Prime (q-n) n := fun f => ex (live_path (.step f (.stop n)) l)
  have c : ¬q.Prime := by
    intro cp
    exact ne (.inr ⟨k,by rw [eq]; exact cp,p⟩)
  have new : Edge (insertOne q) (q-n) n := .inr ⟨k,.inr eq,.inl p⟩
  have now : Live (insertOne q) n :=
    mono_typ l fun _ d => append_drop (transfer_drop (fun _ t => .inl t) d) new
  obtain ⟨y,u,v,t⟩ := s
  have child : Edge Nat.Prime (q-n) y := .inr u
  refine ⟨w,c,l,ne,new,now,y,child,v,t,?_⟩
  rintro ⟨z,d,e⟩
  cases d with
  | step f _ => exact still_sink h no (by omega) _ f
  | stop => exact ex (live_path (.step child (reflect e (by omega))) l)

theorem shift_typical {V : ℕ → Prop} (v : Typical V) (m : ℕ) :
    Typical (fun q => V (q-m)) := by
  intro a
  filter_upwards [(Small.add (Plan.small_half v) v) a,
    eventually_ge_atTop (2*m+2)] with X k b
  apply lt_of_le_of_lt _ k
  apply Nat.mul_le_mul_right
  let A := failures V ((X+1)/2)
  let B := failures V X
  apply le_trans _ (show ((A ∪ B).image (fun r => r+m)).card ≤ A.card + B.card
    from card_image_le.trans (card_union_le _ _))
  apply card_le_card
  intro q hq
  simp only [failures,mem_filter,band,mem_Ico] at hq
  apply mem_image.mpr
  refine ⟨q-m,?_,by omega⟩
  simp only [mem_union,A,B,failures,mem_filter,band,mem_Ico]
  rcases lt_or_ge (q-m) X with t|t
  · exact .inl ⟨⟨by omega,by omega⟩,hq.2⟩
  exact .inr ⟨⟨by omega,by omega⟩,hq.2⟩

theorem direct_many {a b n : ℕ}
    (fixed : Many (Candidate a b n)) (v : Typical (Live Nat.Prime))
    (w : Typical (Low 2)) (h : 2 < n) (no : ¬Split n) (ex : ¬Live Nat.Prime n) :
    Many (Direct a b n) :=
  residual fixed (shift_typical (v.and w) n) (Eventually.of_forall
    (fun _ _ _ g k => direct_hit h no ex g k.1 k.2))

/-- Old failures at exceptional peaks do not need to be tested.
In the edited graph the sole test is at the source of a new edge. -/
theorem live_direct_criterion {a b : ℕ}
    (e : Expand Nat.Prime) (p : ManyParents Nat.Prime) (z : Live Nat.Prime 0)
    (w : Typical (Low 2)) (fixed : ∀ n, Many (Candidate a b n)) :
    (∀ m, 2 < m → Split m) ↔
      (∀ r, Live Nat.Prime r → Join Nat.Prime r) ∧
      (∀ n, ¬Many (Direct a b n)) := by
  constructor
  · intro gb
    refine ⟨fun r _ x y _ _ => ⟨0,all_zero gb x,all_zero gb y⟩,?_⟩
    rintro n ⟨c,k⟩
    obtain ⟨X,h,big⟩ := (k.and (eventually_ge_atTop 1)).exists
    have empty : Surgery.mass (Direct a b n) X = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro q g
      simp only [mem_filter] at g
      exact (direct_bad g.2).2 (full gb q _)
    rw [empty,zero_mul,zero_mul] at h
    omega
  rintro ⟨j,k⟩ m h
  by_contra no
  by_cases l : Live Nat.Prime m
  · have sink : stopAt Nat.Prime m :=
      fun y f => no ((split_iff h).mpr ⟨y,(edge_prime h).mp f⟩)
    obtain ⟨r,t,_,bad⟩ := live_fork e p z l sink (by omega)
    exact bad (j r t)
  exact k m (direct_many (fixed m) (good_typical e p) w h no l)
end Xinghan.RoughLift

#print axioms Xinghan.RoughLift.model
#print axioms Xinghan.RoughLift.near_fork
#print axioms Xinghan.RoughLift.uniform
#print axioms Xinghan.RoughLift.composite_criterion
#print axioms Xinghan.RoughLift.live_direct_criterion
