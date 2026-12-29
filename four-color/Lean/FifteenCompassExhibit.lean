import FifteenCompassOutcome

/-!
固定 16 顶点网的实边 8、11、23，拆成六张起始盘。前三盘每盘有点，其中一盘放两个。后三盘留空。读数依次对应 AB、AC、BC 两个一点盘。
-/
namespace Xinghan.Marked.Compass

open Q Exchange Pivot Wide Exchange.Sixteen

abbrev Triple := Bool × Bool × Bool

structure Exhibit where
  rows : List (List Nat)
  tags : List (List Nat)

def threeSeats : List Nat := [0,1,2]
def blankSeats : List Nat := [5,4,3]
def edges : List Nat := [8,11,23]
def label (z : Exhibit) (e : Nat) := z.tags[e]?.getD []

def Prepared (z : Exhibit) : Prop :=
  fits Sixteen.web (label z) z.rows = true ∧
  edges.map (label z) = [[0],[1],[2]] ∧
  checkRows (blankSeats++threeSeats) z.rows = true ∧ z.rows.length = 8

def triple (w : Nat → Nat → Bool) : Triple := (w 0 1,w 0 2,w 1 2)

def meter (z : Exhibit) := light blankSeats threeSeats z.rows

def Gives (z : Exhibit) (t : Triple) := Prepared z ∧ triple (meter z) = t

def Outcome (t : Triple) := ∃ z, Gives z t

theorem short {z : Exhibit} {k t : List Nat} {gs : List (List Nat)}
    (q : Prepared z) (order : blankSeats.Perm (k++t))
    (r : reduce k z.rows = some gs) :
    triple (meter z) = triple (light t threeSeats gs) := by
  obtain ⟨_,_,v,m⟩ := q
  obtain ⟨c,u⟩ := checkRows_iff.mp v
  have p := order.append_right threeSeats
  have n := (p.nodup_iff.mp (show (blankSeats++threeSeats).Nodup by decide))
  have g : used ((k++t)++threeSeats) z.rows := fun _ a _ b => p.subset (u _ a _ b)
  have len : z.rows.length = 2*(k++t).length+2 := by rw [m,← order.length_eq]; rfl
  rw [meter,light_order order (List.Perm.refl _),triple,triple]
  rw [remaining n c g len r (a:=0) (b:=1) (by decide) (by decide) (by decide),
      remaining n c g len r (a:=0) (b:=2) (by decide) (by decide) (by decide),
      remaining n c g len r (a:=1) (b:=2) (by decide) (by decide) (by decide)]

def finalRows (z : Exhibit) (k : List Nat) := (reduce k z.rows).getD []

theorem direct {z : Exhibit} {k t : List Nat} {bits : Triple} (q : Prepared z)
    (order : blankSeats.Perm (k++t)) (r : (reduce k z.rows).isSome = true)
    (v : triple (light t threeSeats (finalRows z k)) = bits) : Gives z bits := by
  have h : reduce k z.rows = some (finalRows z k) := by
    rw [finalRows]
    cases e : reduce k z.rows with
    | none => rw [e] at r; contradiction
    | some => rfl
  exact ⟨q,(short q order h).trans v⟩

end Xinghan.Marked.Compass
