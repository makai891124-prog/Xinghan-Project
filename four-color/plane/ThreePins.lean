import SameReading

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D} {b : D → Bool} {u v : D → Digit}


variable {J I : Type} [Fintype I] [Fintype D] {j : D → I} {p q r : I → Digit}

theorem pay_except [Fintype J] (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (hj : Grouped G u j) (o : D) (w : J → D)
    (cover : ∀ x, b x = true → G.cface o x ∨ ∃ y, G.cface (w y) x)
    (ok : ∃ s, Quiet (fun i => matrix G u j (w i)) s ∧ Live s) : G.FourColorable := by
  obtain ⟨s,hs,hv⟩ := ok
  have hf := vary_flux hu hj hv
  apply colour_pins hp h hb hf
  apply leave_one hp hc h hb hf o (r := (Finset.univ : Finset J).toList.map w)
  · intro x hx
    rcases cover x hx with e|⟨a,ha⟩
    · exact Or.inl e
    · exact Or.inr ⟨w a,List.mem_map.mpr
        ⟨a,Finset.mem_toList.mpr (Finset.mem_univ a),rfl⟩,ha⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    rw [read_matrix]
    exact hs a

/-- No nonvanishing assumption on any of the three partial records.
    Only the retained rows have to vanish before reconstruction. -/
theorem three_pins [Fintype J] (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (hj : Grouped G u j) (o : D) (w : J → D)
    (cover : ∀ x, b x = true → G.cface o x ∨ ∃ y, G.cface (w y) x)
    (small : Fintype.card J ≤ 2) (h1 : Quiet (fun i => matrix G u j (w i)) p)
    (h2 : Quiet (fun i => matrix G u j (w i)) q)
    (h3 : Quiet (fun i => matrix G u j (w i)) r)
    (hs : SignedFrame p q r) : G.FourColorable :=
  pay_except hp hc h hb hu hj o w cover (two_rows h1 h2 h3 hs small)

end Xinghan.Plane
