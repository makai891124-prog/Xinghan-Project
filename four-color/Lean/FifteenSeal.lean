import FifteenControl
import FourteenGaugeResult

/-!
把原工程的同一张五轮圆盘接成完整三角面表。五片扇叶共用一个中心。
对任意整数模数证明沿面的局部闭合可在整张表上积分，包含模数为零的情形。
-/

namespace Xinghan.Marked

open Classical
open Xinghan.Reduction
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Joint (CyclicFace)
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint

variable {V : Type} {G : Graph V} {v x y u : V} {Y : Seat → V} {s : List V}
  {fs : List (Face V)} {W : V → V → Int} {k : Int}

def seats : List Seat := [.p,.q,.r,.s,.t]

def petal (v : V) (Y : Seat → V) (i : Seat) : Face V := (v,Y (Shadow.next i),Y i)

def sealedFaces (v : V) (Y : Seat → V) (fs : List (Face V)) := seats.map (petal v Y) ++ fs

theorem petal_mem (v : V) (Y : Seat → V) (i : Seat) (fs : List (Face V)) :
    petal v Y i ∈ sealedFaces v Y fs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,by cases i <;> decide,rfl⟩)

theorem seal_real (m : Completion.scene G s v Y fs) : validFaces G (sealedFaces v Y fs) := by
  intro f hf
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨m.wheel.spoke _,G.symm (m.wheel.ring _),G.symm (m.wheel.spoke _)⟩
  obtain ⟨a,b,c⟩ := m.shortest.1.1 f h
  exact ⟨a.1,b.1,c.1⟩

theorem disc_closed (q : Gauge.flat (sealedFaces v Y fs) k W) : Gauge.flat fs k W := by
  intro a b c h
  apply q
  exact h.imp (List.mem_append_right _) (Or.imp (List.mem_append_right _) (List.mem_append_right _))

theorem one_center (m : Fixed.Wheel G v Y) (f : Gauge.skew G k W)
    (q : Gauge.flat (sealedFaces v Y fs) k W) (p : V → Int)
    (a : ∀ x y, (cut G v).edge x y → k ∣ W x y - (p y - p x)) :
    ∀ y, G.edge v y → k ∣ W v y - (p y - (p (Y .p) - W v (Y .p))) := by
  let b : Seat → Int := fun i => p (Y i) - W v (Y i)
  have hop (i : Seat) : k ∣ b i - b (Shadow.next i) := by
    let j := Shadow.next i
    have t := q v (Y j) (Y i) (.inl (petal_mem v Y i fs))
    have r := a _ _ ((cut G v).symm (m.edge i))
    have l := f v _ (m.spoke i)
    have u := Int.dvd_sub (Int.dvd_sub t r) l
    rw [show b i - b (Shadow.next i) =
        W v (Y j) + W (Y j) (Y i) + W (Y i) v -
          (W (Y j) (Y i) - (p (Y i) - p (Y j))) - (W v (Y i) + W (Y i) v) by
      unfold b j; omega]
    exact u
  have next (i : Seat) (h : k ∣ b .p - b i) : k ∣ b .p - b (Shadow.next i) := by
    have t := Int.dvd_add h (hop i)
    rw [show b .p - b i + (b i - b (Shadow.next i)) = b .p - b (Shadow.next i) by omega] at t
    exact t
  have first (i : Seat) : k ∣ b .p - b i := by
    have hq : k ∣ b .p - b .q := hop .p
    have hr : k ∣ b .p - b .r := next .q hq
    have hs : k ∣ b .p - b .s := next .r hr
    cases i
    · simp
    · exact hq
    · exact hr
    · exact hs
    exact next .s hs
  have all (i : Seat) : k ∣ W v (Y i) - (p (Y i) - (p (Y .p) - W v (Y .p))) := by
    rw [show W v (Y i) - (p (Y i) - (p (Y .p) - W v (Y .p))) = b .p - b i by
      unfold b; omega]
    exact first i
  intro y h
  have t := (m.rim.2 y).mpr h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl
  · exact all .p
  · exact all .q
  · exact all .r
  · exact all .s
  exact all .t

theorem seal_exact (m : Completion.scene G s v Y fs) :
    Gauge.exact_table G (sealedFaces v Y fs) := by
  intro k W f q
  obtain ⟨p,a⟩ := Gauge.on_disk m k W (fun i j e => f i j e.1) (disc_closed q)
  have h := one_center m.wheel f q p a
  let b := p (Y .p) - W v (Y .p)
  refine ⟨fun x => if x = v then b else p x,?_⟩
  intro x y e
  by_cases t : x = v
  · subst x
    have u : y ≠ v := fun r => G.irr v (r ▸ e)
    simpa only [b,ite_true,ite_eq_right u] using h y e
  by_cases u : y = v
  · subst y
    simp only [ite_true,ite_eq_right t]
    have l := Int.dvd_sub (f x v e) (h x (G.symm e))
    rw [show W x v - (b - p x) = W x v + W v x -
      (W v x - (p x - (p (Y .p) - W v (Y .p)))) by unfold b; omega]
    exact l
  simpa only [ite_eq_right t,ite_eq_right u] using a x y ⟨e,t,u⟩

end Xinghan.Marked
