import FifteenExchangeShear

/-!
下界。任给一个能重建原表的分解，从中消去一次非零读数，至少能省下一对。
-/
namespace Xinghan.Marked.Exchange

variable {S : Type}
variable {s : List S} {a b i j : S} {w g : S → S → Bool}
variable {u v z : S → Bool}
variable {l : List (Layer S)}

theorem tilt_self (m : z a = true) : tilt z a z = fun _ => false := by
  funext x
  simp [tilt,m]

theorem cut_one (k : sum l a b = true) :
    ∃ z r, r.length + 1 = l.length ∧ ∀ i j, trim z a (sum l) i j = sum r i j := by
  induction l with
  | nil => contradiction
  | cons m l ih =>
    obtain ⟨u,v⟩ := m
    by_cases h : u a = true
    · refine ⟨u,change u a l,by simp [change],fun i j => ?_⟩
      rw [sum_change]
      change (pair (tilt u a u) (tilt u a v) i j ^^ sum (change u a l) i j) = _
      simp [pair,tilt_self h]
    by_cases e : v a = true
    · refine ⟨v,change v a l,by simp [change],fun i j => ?_⟩
      rw [sum_change]
      change (pair (tilt v a u) (tilt v a v) i j ^^ sum (change v a l) i j) = _
      simp [pair,tilt_self e]
    have g : sum l a b = true := by simpa [sum,pair,h,e] using k
    obtain ⟨z,r,le,y⟩ := ih g
    refine ⟨z,(tilt z a u,tilt z a v)::r,by simp [le],fun i j => ?_⟩
    change trim z a (fun x y => pair u v x y ^^ sum l x y) i j = _
    rw [trim_add,pair_tilt,y,sum]

theorem deflate (p : Realizes s w l) (ha : a ∈ s) (hb : b ∈ s) (k : w a b = true) :
    ∃ r, r.length + 1 = l.length ∧ Realizes s (clear w a b) r := by
  obtain ⟨z,r,n,y⟩ := cut_one ((p _ ha _ hb).symm.trans k)
  have d : Realizes s (trim z a w) r := by
    intro x i t j
    rw [← y,trim,trim,pair,pair,p _ i _ j,p _ ha _ j,p _ ha _ i]
  refine ⟨change (w a) b r,by simpa [change] using n,fun x i t j => ?_⟩
  rw [← trim_collapse z k]
  exact d.shift _ hb _ i _ j

end Xinghan.Marked.Exchange
