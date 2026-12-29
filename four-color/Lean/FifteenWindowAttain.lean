import FifteenWindowSharing

/-!
明确给出两份任意长度的重复轮表。整数和奇数模数使用八轮核心，正偶数使用九轮核心。实际请求与上节相同。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def initial : Route := [7,2,5,0,8].map rim
def middle : Schedule := (eight.drop 1).take 6
def terminal : Route := [11,1,6,5,0].map rim
def finalRow : Route := [11,4,9,0,1].map rim
def ordinary (n : Nat) := weave initial terminal middle n
def paired (n : Nat) := weave initial finalRow (middle++[terminal]) n

theorem eight_eq : block initial terminal middle=eight := rfl
theorem nine_eq : block initial finalRow (middle++[terminal])=nine := rfl

def Meets (d n k : Nat) (cost : Int) (L : Schedule) :=
  Real L ∧ Solid d (n+1) L ∧ L.length=k ∧ bill L=cost

def Optimal (d n k : Nat) (cost : Int) (L : Schedule) :=
  Meets d n k cost L ∧ ∀ S,Solid d (n+1) S →
    k≤S.length ∧ (proper S → cost≤bill S)

theorem ordinary_hits (u : Reads d eight) (n : Nat) :
    Meets d n (span 7 n) (budget 7 n 0) (ordinary n) := by
  have g : Real (block initial terminal middle) := real_eight
  have k : (ordinary n).length=span 7 n := rounds initial terminal middle n
  have v : excess (ordinary n)=0 :=
    light (a:=initial) (b:=terminal) (M:=middle) (by rw [eight_eq];exact cheap) n
  refine ⟨true_routes g n,solid (a:=initial) (b:=terminal) (M:=middle) u n,k,?_⟩
  unfold excess at v
  rw [k] at v
  unfold budget
  omega

theorem paired_hits (d n : Nat) :
    Meets d n (span 8 n) (budget 8 n (toll n)) (paired n) := by
  have u : Reads d (block initial finalRow (middle++[terminal])) := unit (certify extra_ok) _
  have g : Real (block initial finalRow (middle++[terminal])) := real_nine
  have k : (paired n).length=span 8 n := rounds initial finalRow (middle++[terminal]) n
  have h : price finalRow=149 := by
    have p := prices
    rw [nine,List.map_append,first_prices] at p
    change _=([143,143,143,143,143,143,143,143] : List Int)++[149] at p
    have z := List.append_cancel_left p
    change [price finalRow]=[149] at z
    exact (List.cons.inj z).1
  have v : excess (paired n)=toll n := (front (a:=initial) (M:=middle++[terminal])
    (fun e m => cheap e m) h n).1
  refine ⟨true_routes g n,solid u n,k,?_⟩
  unfold excess at v
  rw [k] at v
  unfold budget
  omega

end Xinghan.Marked.Listen.Hear.Census.Window
