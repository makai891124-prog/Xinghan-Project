import Mobile

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D} {b : D → Bool} {u v : D → Digit}


variable [Fintype D]

def halves (G : Hypermap D) (x : D) : Side G × Bool :=
  (side G x,decide (x = flagAt G (side G x)))

theorem two_sides (h : G.Plain) : Fintype.card D = 2 * Fintype.card (Side G) := by
  let join : Side G × Bool → D := fun p =>
    if p.2 then flagAt G p.1 else G.edge (flagAt G p.1)
  have hj : LeftInverse join (halves G) := by
    intro x
    change (if decide (x = flagAt G (side G x)) then flagAt G (side G x)
      else G.edge (flagAt G (side G x))) = x
    rcases two_flags h (side_flag G (side G x)) with e|e
    · exact (ite_eq_left (decide_eq_true e)).trans e.symm
    · have ne : x ≠ flagAt G (side G x) :=
        fun eq => (G.plainP.mp h _ (Set.mem_univ _)).2 (e.symm.trans eq)
      exact (ite_eq_right (by simp [ne])).trans e.symm
  have hk : RightInverse join (halves G) := by
    rintro ⟨i,_|_⟩
    · change halves G (G.edge (flagAt G i)) = (i,false)
      have ne := (G.plainP.mp h (flagAt G i) (Set.mem_univ _)).2
      simp [halves,same_side,side_flag,ne]
    · change halves G (flagAt G i) = (i,true)
      simp [halves,side_flag]
  let equiv : D ≃ Side G × Bool := ⟨_,_,hj,hk⟩
  rw [Fintype.card_congr equiv,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

/-- Each fixed edge has exactly one marked side, even for multiple edges. -/
def staticFlags (h : G.Plain) (hb : Pins G b) :
    {x // b x = true} ≃ {e : Side G // ¬free G b (flagAt G e)} := by
  let toSide := fun x : {x // b x = true} =>
    (⟨side G x.val,fun h0 => by
       have eq := ((mobile_iff h b _).mp h0).1
       exact Bool.noConfusion (x.property.symm.trans eq)⟩ :
     {e : Side G // ¬free G b (flagAt G e)})
  refine Equiv.ofBijective toSide ⟨?_,?_⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    have eq : side G x = side G y := congrArg Subtype.val he
    rcases two_flags h eq with e|e
    · exact Subtype.ext e.symm
    · rw [e,hb.apart x hx] at hy
      contradiction
  · rintro ⟨e,he⟩
    by_cases hx : b (flagAt G e) = true
    · exact ⟨⟨_,hx⟩,Subtype.ext (side_flag G _)⟩
    · have hy : b (G.edge (flagAt G e)) = true := by
        by_contra hh
        exact he ⟨Bool.eq_false_iff.mpr hx,Bool.eq_false_iff.mpr hh⟩
      exact ⟨⟨_,hy⟩,Subtype.ext ((same_side G _).trans (side_flag G _))⟩

def pinWeight (b : D → Bool) : ℕ := Fintype.card {x // b x = true}

theorem split_sides (h : G.Plain) (hb : Pins G b) :
    Fintype.card (Mobile G b) + pinWeight b = Fintype.card (Side G) := by
  unfold pinWeight
  rw [Fintype.card_congr (staticFlags h hb)]
  exact split_vertices (fun e : Side G => free G b (flagAt G e))

/-- The number of real binary controls is read directly on the original map.
    Count marked boundary incidences, not distinct neighbours. -/
theorem tribe_budget (hp : G.Planar) (h : G.Plain) (hb : Pins G b) (ht : Spans G b) :
    Fintype.card (Tribe G b) + fcard G.face Set.univ =
      pinWeight b + 2 * nComp G.glink Set.univ := by
  have hm := mobile_euler hp h ht
  have hs := split_sides h hb
  have hh := two_sides h
  have e := G.evenGenus
  unfold EvenGenus eulerLhs eulerRhs at e
  rw [hp] at e
  have hn : Fintype.card (Site G) = fcard G.node Set.univ := count_parts _
  have he : Fintype.card (Side G) = fcard G.edge Set.univ := count_parts _
  omega

theorem connected_budget (hp : G.Planar) (hc : G.Connected) (h : G.Plain)
    (hb : Pins G b) (ht : Spans G b) :
    Fintype.card (Tribe G b) + fcard G.face Set.univ = pinWeight b + 2 := by
  rw [tribe_budget hp h hb ht,hc,mul_one]

end Xinghan.Plane
