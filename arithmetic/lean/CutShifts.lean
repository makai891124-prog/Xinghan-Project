import CutRange

namespace Xinghan.CutRange
open PrimeStep PeakDescent Finset Filter
open scoped Classical

/-- Centres in a dyadic interval representing the fixed difference 2m. -/
noncomputable def shifts (m X : ℕ) :=
  (band X).filter (fun r => Ray r m)

def Thin (m : ℕ) : Prop := Small (fun X => (shifts m X).card)

theorem mem_shifts {m X r : ℕ} :
    r ∈ shifts m X ↔ ∃ q : ℕ, 3 ≤ q ∧ q.Prime ∧ (2*m+q).Prime ∧
      r = m+q ∧ X ≤ m+q ∧ m+q < 2*X := by
  rw [shifts,mem_filter,band,mem_Ico]
  constructor
  · rintro ⟨⟨hl,hu⟩,ht,hp,hq⟩
    exact ⟨r-m,by omega,hq,by rwa [show 2*m+(r-m) = r+m by omega],by omega,by omega,by omega⟩
  · rintro ⟨q,hq,qp,pp,rfl,hl,hu⟩
    exact ⟨⟨hl,hu⟩,by omega,by rwa [show m+q+m = 2*m+q by omega],
      by rwa [show m+q-m = q by omega]⟩

theorem shift_reach {m r : ℕ} (hr : Ray r m) (g : Ground r) : PrimeReach m :=
  (Cap.down ((ray_iff (by have := hr.1; omega)).mp hr) le_rfl (g.cap le_rfl)).ambient

theorem thin_of_unreached (h : ∀ k, Plenty k) {m : ℕ} (u : ¬PrimeReach m) :
    Thin m := by
  refine (six h).mono fun X => card_le_card ?_
  intro r hr
  obtain ⟨b,e⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨b,fun g => u (shift_reach e g.ground)⟩

/-- Least globally inaccessible vertex. It has neither a decomposition
nor many shifted prime pairs. -/
theorem dead (h : ∀ k, Plenty k) (u : ¬∀ n, PrimeReach n) :
    ∃ m : ℕ, 2 < m ∧ ¬Split m ∧ Thin m ∧ ¬PrimeReach m ∧ (∀ t < m, PrimeReach t) := by
  push Not at u
  let m := Nat.find u
  have miss : ¬PrimeReach m := Nat.find_spec u
  have prev : ∀ t < m, PrimeReach t := fun _ lt => not_not.mp (Nat.find_min u lt)
  have hm : 2 < m := by
    by_contra! hs
    exact miss (.root _ hs)
  refine ⟨m,hm,?_,thin_of_unreached h miss,miss,prev⟩
  intro s
  obtain ⟨t,e⟩ := (split_iff hm).mp s
  obtain ⟨B,ht⟩ := reach_iff.mp (prev t e.lt)
  exact miss (Cap.up e (le_max_left m B) (ht.mono (le_max_right _ _))).ambient

theorem exact_reach (h : ∀ k, Plenty k) :
    ParallelogramRigidity ↔ ∀ m : ℕ, 2 < m → ¬Split m → Thin m → PrimeReach m := by
  rw [rigidity_iff_reach]
  refine ⟨fun r m _ _ _ => r m,?_⟩
  intro a
  by_contra u
  obtain ⟨m,hm,s,t,v,_⟩ := dead h u
  exact v (a m hm s t)

def Supply : Prop := ∀ m : ℕ, 2 < m → ¬Split m → ¬Thin m

theorem reach (h : ∀ k, Plenty k) (a : Supply) : ∀ m, PrimeReach m :=
  rigidity_iff_reach.mp ((exact_reach h).mpr fun m hm s t => (a m hm s t).elim)

theorem hard_equiv (h : ∀ k, Plenty k) (a : Supply) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔ BinaryGoldbach :=
  ⟨fun e => e.mpr (rigidity_iff_reach.mpr (reach h a)),
    fun b => ⟨fun z => rigidity_iff_reach.mpr (reach_of_binary_goldbach z), fun _ => b⟩⟩

theorem hard_dichotomy (h : ∀ k, Plenty k)
    (e : BinaryGoldbach ↔ ParallelogramRigidity) (g : ¬BinaryGoldbach) :
    ∃ m : ℕ, 2 < m ∧ ¬Split m ∧ Thin m ∧ ¬PrimeReach m :=
  let ⟨m,hm,s,t,u,_⟩ := dead h (fun r => g (e.mpr (rigidity_iff_reach.mpr r)))
  ⟨m,hm,s,t,u⟩

noncomputable def clashes (m X : ℕ) :=
  (shifts m X).filter fun r => Route 6 r ∧ Mixed r ∧ Collision r

/-- A fixed unsplit vertex with many shifted primes forces many
mixed peaks. This concerns collisions, not necessarily failures of
JoinAt at each of those peaks. -/
theorem many_clashes (h : ∀ k, Plenty k) {m : ℕ}
    (hm : 2 < m) (s : ¬Split m) (a : ¬Thin m) :
    ¬Small (fun X => (clashes m X).card) := by
  intro b
  apply a
  refine ((six h).add b).mono fun X => ?_
  have sub : shifts m X ⊆ exceptions X ∪ clashes m X := by
    intro r hr
    obtain ⟨p,e⟩ := mem_filter.mp hr
    have hl := e.1
    have f : Fall r m := (ray_iff (by omega)).mp e
    by_cases g : Route 6 r
    · have tm : Terminal m := fun _ k => s ((split_iff hm).mpr ⟨_,k⟩)
      have tz : Terminal 0 := fun _ k => by have := k.lt; omega
      have c : Collision r := ⟨m,0,tm,tz,by omega,.cons f (.stop m),g.ground⟩
      have d : Mixed r := by
        have gr := g.ground
        cases gr with
        | stop => omega
        | cons j v => exact ⟨_,m,j,f,v,fun y => s (y.split hm)⟩
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hr,g,d,c⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨p,g⟩))
  exact (card_le_card sub).trans (card_union_le _ _)

theorem mixed_test (h : ∀ k, Plenty k) (a : Supply) :
    BinaryGoldbach ↔ Small (fun X => ((band X).filter Mixed).card) := by
  constructor
  · intro bg
    refine small_zero.mono fun X => ?_
    have empty : (band X).filter Mixed = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨_,v,_,_,_,t⟩ := (mem_filter.mp hr).2
      exact t (goldbach_iff_ground.mp bg v)
    simp [empty]
  · intro b m hm
    rcases hm.eq_or_lt with he|hl
    · exact ⟨2,2,Nat.prime_two,Nat.prime_two,le_rfl,by omega⟩
    by_contra s
    apply many_clashes h hl s (a m hl s)
    refine b.mono fun X => card_le_card ?_
    intro r hr
    obtain ⟨p,_,e,_⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(mem_filter.mp p).1,e⟩

end Xinghan.CutRange
