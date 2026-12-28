import FourteenSilentCutResult

/-! 九个盘内及圈上顶点与一个待补中心。逐边核对给定的三份着色，不搜索所有着色。 -/

namespace Xinghan.Joint.ExchangeDisk

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)

inductive Point where
  | P | Q | R | S | T | U | I | V | W | O

open Point

inductive listed : Point → Point → Prop where
  | ePQ : listed P Q
  | eQU : listed Q U
  | eUP : listed U P
  | eQR : listed Q R
  | eRS : listed R S
  | eSQ : listed S Q
  | eSU : listed S U
  | eSI : listed S I
  | eIU : listed I U
  | eST : listed S T
  | eTI : listed T I
  | eUV : listed U V
  | eVP : listed V P
  | eUW : listed U W
  | eWV : listed W V
  | eIW : listed I W
  | eTW : listed T W
  | eTV : listed T V
  | eTP : listed T P
  | eOP : listed O P
  | eOQ : listed O Q
  | eOR : listed O R
  | eOS : listed O S
  | eOT : listed O T

def graph : Graph Point where
  edge x y := listed x y ∨ listed y x
  symm h := h.symm
  irr x h := by rcases h with k|k <;> cases k

def rim : Seat → Point
  | .p => P
  | .q => Q
  | .r => R
  | .s => S
  | .t => T

abbrev disk := cut graph O
abbrev ca := tones .A
abbrev cb := tones .B
abbrev cc := tones .C
abbrev cd := tones .D

def initial (t : Bool) : Point → Color
  | P | R | I | O => ca
  | S => cc
  | Q => cb
  | T | U => cd
  | V => if t then cc else cb
  | W => if t then cb else cc

def finish : Point → Color
  | P | S | W => cc
  | Q | I | V => cb
  | R | T | U => ca
  | O => cd

theorem start_good (t : Bool) : Proper disk.edge (initial t) := by
  intro i j e
  obtain ⟨k,n,l⟩ := e
  rcases k with f|f <;> cases f <;> simp_all [initial,ca,cb,cc,cd,tones] <;> split <;> simp

theorem finished : Proper graph.edge finish := by
  intro i j e
  rcases e with f|f <;> cases f <;> simp [finish,ca,cb,cc,cd,tones]

theorem exit : DoubleUse graph O := by
  exact ⟨finish,P,S,R,T,fun _ _ e => finished _ _ e.1,
    .inl .eOP,.inl .eOS,.inl .eOR,.inl .eOT,(by intro h; cases h),(by intro h; cases h),
    (by intro h; cases h),(by intro h; cases h),rfl,rfl⟩

end Xinghan.Joint.ExchangeDisk
