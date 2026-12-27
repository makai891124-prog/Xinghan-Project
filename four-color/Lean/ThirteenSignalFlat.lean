import ThirteenSignalWeight
import ThirteenSignalAlpha
import ThirteenSignalBeta
import ThirteenSignalGamma

/-! 局部延续与反向关系合并，任意三角形上的有向和为零。 -/

namespace Xinghan.Joint.Fifteen

open Classical

variable {x y z : Log}

theorem Log.reverse_mark (x y : Log) : x.rev.mark y.rev ↔ y.mark x :=
  or_comm

theorem Log.direct (h : x.face y z) (w : x.forward y) : x.divide y z := by
  rcases w with w|w|w
  · exact alpha_divide h w
  · exact beta_divide h w
  exact gamma_divide h w

theorem Log.pass (h : x.face y z) (s : x.mark y) : x.divide y z := by
  rcases s with a|b
  · exact direct h a
  have t := direct (exchange (reverse h)) b
  simp only [divide,reverse_mark] at t ⊢
  grind only

theorem Log.flat (h : x.face y z) : x.index y + y.index z + z.index x = 0 := by
  have one {a b c : Log} (u : a.face b c) (v : a.mark b) :
      a.index b + b.index c + c.index a = 0 := by
    obtain ⟨hit,anti,p,q,r⟩ := pass u v
    unfold index unitOf
    grind only
  have positive {a b c : Log} (u : a.face b c)
      (v : a.mark b ∨ b.mark c ∨ c.mark a) :
      a.index b + b.index c + c.index a = 0 := by
    rcases v with t|t|t
    · exact one u t
    · have := one (pivot u) t
      omega
    have := one (pivot (pivot u)) t
    omega
  by_cases p : x.mark y ∨ y.mark z ∨ z.mark x
  · exact positive h p
  by_cases n : y.mark x ∨ x.mark z ∨ z.mark y
  · have := positive (exchange h) n
    have := reverse_index x y
    have := reverse_index y z
    have := reverse_index z x
    omega
  simp only [not_or] at p n
  simp [index,unitOf,p.1,p.2.1,p.2.2,n.1,n.2.1,n.2.2]

end Xinghan.Joint.Fifteen
