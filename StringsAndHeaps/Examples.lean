import StringsAndHeaps.Order
import StringsAndHeaps.Conflict
import StringsAndHeaps.TraceEquivalence
import StringsAndHeaps.TraceNorm
import StringsAndHeaps.NormalForm
import StringsAndHeaps.TraceCorrectness
import StringsAndHeaps.Heap
import StringsAndHeaps.HeapNorm

inductive Clothing : Type where
  | A | K | P | S | T : Clothing

def clCnflRel (x y : Clothing) : Bool :=
  match x, y with
  | .A, .P => true
  | .P, .A => true
  | .K, .T => true
  | .T, .K => true
  | .A, .A => true
  | .K, .K => true
  | .P, .P => true
  | .S, .S => true
  | .T, .T => true
  | _,  _  => false

theorem clCnfl_refl : clCnflRel x x := by
  cases x <;> simp [clCnflRel]

theorem clCnfl_sym {x y : Clothing} : clCnflRel x y = clCnflRel y x := by
  cases x <;> cases y <;> simp [clCnflRel] at *

def clCnfl : Conflict Clothing :=
  Conflict.mk clCnflRel
              clCnfl_refl
              clCnfl_sym

def clOrderRel (x y : Clothing) : Bool :=
  match x, y with
  | .A, .K => true
  | .A, .P => true
  | .A, .S => true
  | .A, .T => true
  | .K, .P => true
  | .K, .S => true
  | .K, .T => true
  | .P, .S => true
  | .P, .T => true
  | .S, .T => true
  | _,  _  => false


theorem clOrderRel_irr {a : Clothing} : ¬ (clOrderRel a a) := by
  cases a <;> simp [clOrderRel]

theorem clOrderRel_trns {a b c : Clothing} : clOrderRel a b → clOrderRel b c → clOrderRel a c := by
  intro p q
  cases a <;> cases b <;> cases c <;> simp [clOrderRel] at *

theorem clOrderRel_trich {a b : Clothing} : a = b ∨ clOrderRel a b ∨ clOrderRel b a := by
  cases a <;> cases b <;> simp [clOrderRel] at *

instance : ToString Clothing where
  toString
    | Clothing.A => "A"
    | Clothing.K => "K"
    | Clothing.P => "P"
    | Clothing.S => "S"
    | Clothing.T => "T"

def clOrder : STO Clothing :=
  STO.mk clOrderRel
           clOrderRel_irr
           clOrderRel_trns
           clOrderRel_trich


def cl1 : List Clothing := [.A, .P, .K, .S, .T]
def cl2 : List Clothing := [.P, .A, .K, .S, .T]
def cl3 : List Clothing := [.A, .K, .P, .S, .T]
def cl4 : List Clothing := [.A, .T, .K, .P, .S]

def norm1 := norm clCnfl clOrder cl1
def norm2 := norm clCnfl clOrder cl2
def norm3 := norm clCnfl clOrder cl3
def norm4 := norm clCnfl clOrder cl4

#eval norm1
--[[P, T], [A, K, S]]
#eval norm2
--[[A, T], [K, P, S]]
#eval norm3
--[[P, T], [A, K, S]]
#eval norm4
--[[K, P], [A, S, T]]
#eval emb norm1
--[S, K, A, T, P]
#eval emb norm2
--[S, P, K, T, A]
#eval emb norm4
--[T, S, A, P, K]

#eval @equivalent Clothing clCnfl clOrder  cl1 cl2
--isFalse
#eval @equivalent Clothing clCnfl clOrder  cl1 cl3
--isTrue
#eval @equivalent Clothing clCnfl clOrder  cl1 cl4
--isFalse

def cl5 : List Clothing := [.A, .K]
theorem cl5_noConflict : NoConflict clCnfl cl5 := by
  simp[NoConflict, cl5,]
  apply And.intro
  . simp[clCnfl, clCnflRel]
  . simp[clCnfl, clCnflRel]
def heap1 := trivialHeap clCnfl cl5 cl5_noConflict

def cl6 : List Clothing := [.S, .P]
theorem cl6_noConflict : NoConflict clCnfl cl6 := by
  simp[NoConflict, cl6,]
  apply And.intro
  . simp[clCnfl, clCnflRel]
  . simp[clCnfl, clCnflRel]
def heap2 := trivialHeap clCnfl cl6 cl6_noConflict

def cl7 : List Clothing := [.T]
theorem cl7_noConflict : NoConflict clCnfl cl7 := by
  simp[NoConflict, cl7,]
def heap3 := trivialHeap clCnfl cl7 cl7_noConflict

def heapProd := prod heap1 (prod heap2 heap3)
def heapProd2 := prod heap3 (prod heap2 heap1)
def heapProd3 := prod heap1 (prod heap3 heap2)

def norm5 := heapToNorm clOrder heapProd
def norm6 := heapToNorm clOrder heapProd2
def norm7 := heapToNorm clOrder heapProd3

#eval norm5
--[[P, T], [A, K, S]]
#eval norm6
--[[A, K], [P, S, T]]
#eval norm7
--[[P, T], [A, K, S]]
