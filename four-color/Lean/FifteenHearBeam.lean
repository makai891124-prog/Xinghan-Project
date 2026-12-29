import FifteenListenTotal

/-!
把一题写成五个三进制数。第一位选择一组，后四位指定四个盲点。任给这五位都能用同一立方体的真实加点实现。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}

/-- A nonzero linear form on the two-dimensional field has precisely one
    blind spot on its three nonzero values. -/
def side (t i : P) := decide (i≠t)

def measure (q x : State) := side q.core x.core ^^ (side q.first x.first ^^
    (side q.second x.second ^^ side q.third x.third))

def lamp (q x : State) := decide (q.total=x.total) && measure q x

def shape (p : Probe) : State :=
  let m := mirror p
  let h := phase p
  ⟨focus p,-(m.core+h),-(m.first+h),-(m.second+h),-(m.third+h)⟩

def make (q : State) : Probe :=
  ⟨fill ⟨-q.total,-q.core,-q.first,-q.second,-q.third⟩,(.z,.z,.z)⟩

theorem done (q : State) : shape (make q)=q := by
  have n : -P.z=P.z := rfl
  simp only [shape,make,focus,mirror,saved,phase,bucket,n,pz,zp,nn]

theorem phase_bit (v w : P) :
    (bits (exp v * exp w)).2=side (-w) v := by
  cases v <;> cases w <;> rfl

theorem linear (p : Probe) (x : State) : ray (lift x) p=measure (shape p) x := by
  rw [product_row]
  simp only [measure,shape,pair,bulb,lift,merge,qbits,phase_bit]

def high (a : Dist) := decide (a=.hi)

theorem actual (p : Probe) (d : Table) :
    high (askAt d p)=lamp (shape p) (save d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [high,decide_eq_true_eq,beam,lamp,Bool.and_eq_true,linear]
  rfl

end Xinghan.Marked.Listen.Hear
