import FifteenTradeBits

/-!
第 2 组余下十四人。提前用一点问 0010。若灭，第三位已知，只需三问。若亮，再补一道确认第三位的题。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def sideList := [twins .b .a,twins .b .b,forkAt .b .a false]
def sideTest := forkAt .b .a true
def longSide := series (sideList ++ [forkAt .b .b true])
def shortSide := series sideList

def AtSide (x : State) := P.b=x.total ∧ late x

theorem side_init (d : AtSide x) : initial .b x := by
  refine ⟨d.1,?_⟩
  rw [bar_value d.1,d.2.1,d.2.2]; rfl

theorem sides (h : AtSide x) (k : AtSide y)
    (a : ∀ i∈sideList,lamp i x=lamp i y) (m : x.second=y.second) : x=y := by
  have p := a (twins .b .a) List.mem_cons_self
  have q := a (twins .b .b) (by simp [sideList])
  have s := a (forkAt .b .a false) (by simp [sideList])
  have e : side .z x.first=side .z y.first := by
    rw [← read_joint h.1,← read_joint k.1,p,q]
  rw [ask1 (side_init h),ask1 (side_init k)] at s
  have first' := two_read (by decide : P.b≠.z) e s
  have t := h.2.2.trans k.2.2.symm
  simp only [block,first',m,Bool.xor_left_inj] at t
  have last := h.2.1.trans k.2.1.symm
  rw [same_group (q:=twins .b .a) h.1,same_group (q:=twins .b .a) k.1] at p
  simp only [twins,measure,first',m,last,Bool.xor_left_inj] at p
  exact build (h.1.symm.trans k.1) (paired t p) first' m last

theorem short_side (h : AtSide x) (k : AtSide y) (u : lamp sideTest x=false)
    (v : lamp sideTest y=false) (e : see x shortSide=see y shortSide) : x=y := by
  apply sides h k (by_series _ e)
  rw [sideTest,ask1 (side_init h)] at u
  rw [sideTest,ask1 (side_init k)] at v
  simp [spot,side] at u v
  exact u.trans v.symm

theorem long_side (h : AtSide x) (k : AtSide y)
    (w : lamp sideTest x=lamp sideTest y) (e : see x longSide=see y longSide) : x=y := by
  have a := by_series _ e
  apply sides h k (fun i hi => a i (List.mem_append_left _ hi))
  have f := a (forkAt .b .b true) (by simp)
  rw [ask2 (side_init h),ask2 (side_init k)] at f
  rw [sideTest,ask1 (side_init h),ask1 (side_init k)] at w
  exact identify f w

end Xinghan.Marked.Listen.Hear.Trade
