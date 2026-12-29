import FifteenFacesGauge

/-!
在三种非零记号之间，两个不同的比较值能确定一个记号。给出同一张面图、核心和一个外侧位置，余下两处不再有歧义。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}


def entries (i j t u v : P) (r : P) := if r=i then t else if r=j then u else v

theorem three_writes (h : Fee.Flip i j k) (t u v w : P) :
    let x := assemble (entries i j t u v) w
    axis x i=t ∧ axis x j=u ∧ axis x k=v := by
  simp [axes,entries,h.1.symm,h.2.1.symm,h.2.2.symm]

theorem unique_two (h : i≠j) (a : side i t=side i u) (b : side j t=side j u) : t=u := by
  by_cases m : t=u
  · exact m
  have z (r : P) (k : side r t=side r u) : t≠r ∧ u≠r := by
    have f : t≠r ↔ u≠r := by simpa [side] using Bool.eq_iff_iff.mp k
    grind
  have l := z i a
  have n := z j b
  rcases Fee.three_values m l.1 l.2 j with e|e|e
  · exact (n.1 e).elim
  · exact (n.2 e).elim
  exact (h e).elim

theorem interpolate (h : i≠j) (v : Bool) : ∃ t,side i t=true ∧ side j t=v := by
  obtain ⟨u,f⟩ := Fee.left_over h
  cases v with
  | false => exact ⟨j,Fee.trivial_test h,by simp [side]⟩
  | true => exact ⟨u,Fee.trivial_test f.2.1,Fee.trivial_test f.2.2⟩

theorem assemble_eq (h : Fee.Flip i j k) (a : x.total=y.total) (b : x.core=y.core)
    (f : axis x i=axis y i) (g : axis x j=axis y j) (l : axis x k=axis y k) : x=y := by
  have e (t : P) : axis x t=axis y t := by
    rcases Fee.three_values h.1 h.2.1 h.2.2 t with rfl|rfl|rfl
    · exact f
    · exact g
    exact l
  exact Trade.build a b (e .z) (e .b) (e .a)

theorem line_unique (h : Fee.Flip i j k) (a : Shows F x) (b : Shows F y)
    (c : x.core=y.core) (e : axis x k=axis y k) : axis x j=axis y j := by
  have u := (a.2.2 i).trans (b.2.2 i).symm
  have v := (a.2.1 i).trans (b.2.1 i).symm
  rw [tally h,tally h,c,e,v] at u
  simp only [Bool.xor_right_inj,Bool.xor_left_inj] at u
  exact unique_two h.1 u ((a.2.1 j).trans (b.2.1 j).symm)

theorem coords_unique (h : Fee.Flip i j k) (a : Shows F x) (b : Shows F y)
    (c : x.core=y.core) (e : axis x k=axis y k) : x=y :=
  assemble_eq h (a.1.trans b.1.symm) c (line_unique (swap h) a b c e)
    (line_unique h a b c e) e

end Xinghan.Marked.Listen.Hear.Faces
