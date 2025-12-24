/* 
 * @copyright (c) 2008, Hedspi, Hanoi University of Technology
 * @author Huu-Duc Nguyen
 * @version 1.0
 */
#include <stdio.h>
#include <stdlib.h>

#include "reader.h"
#include "scanner.h"
#include "parser.h"
#include "semantics.h"
#include "error.h"
#include "debug.h"

Token *currentToken;
Token *lookAhead;

extern SymTab* symtab;

/* ------------------------------------------------ */
void scan(void) {
  Token* tmp = currentToken;
  currentToken = lookAhead;
  lookAhead = getValidToken();
  if (tmp) free(tmp);
}

void eat(TokenType tokenType) {
  if (lookAhead->tokenType == tokenType) scan();
  else missingToken(tokenType, lookAhead->lineNo, lookAhead->colNo);
}

/* =================================================
   PROGRAM & BLOCK
   ================================================= */

void compileProgram(void) {
  Object* program;

  eat(KW_PROGRAM);
  eat(TK_IDENT);

  program = createProgramObject(currentToken->string);
  enterBlock(program->progAttrs->scope);

  eat(SB_SEMICOLON);
  compileBlock();
  eat(SB_PERIOD);

  exitBlock();
}

void compileBlock(void) {
  if (lookAhead->tokenType == KW_CONST) {
    eat(KW_CONST);
    do {
      eat(TK_IDENT);
      checkFreshIdent(currentToken->string);
      Object* c = createConstantObject(currentToken->string);
      eat(SB_EQ);
      c->constAttrs->value = compileConstant();
      declareObject(c);
      eat(SB_SEMICOLON);
    } while (lookAhead->tokenType == TK_IDENT);
  }
  if (lookAhead->tokenType == KW_TYPE) {
    eat(KW_TYPE);
    do {
      eat(TK_IDENT);
      checkFreshIdent(currentToken->string);
      Object* t = createTypeObject(currentToken->string);
      eat(SB_EQ);
      t->typeAttrs->actualType = compileType();
      declareObject(t);
      eat(SB_SEMICOLON);
    } while (lookAhead->tokenType == TK_IDENT);
  }
  if (lookAhead->tokenType == KW_VAR) {
    eat(KW_VAR);
    do {
      eat(TK_IDENT);
      checkFreshIdent(currentToken->string);
      Object* v = createVariableObject(currentToken->string);
      eat(SB_COLON);
      v->varAttrs->type = compileType();
      declareObject(v);
      eat(SB_SEMICOLON);
    } while (lookAhead->tokenType == TK_IDENT);
  }

  compileSubDecls();
  eat(KW_BEGIN);
  compileStatements();
  eat(KW_END);
}

/* =================================================
   FUNCTIONS & PROCEDURES
   ================================================= */

void compileFuncDecl(void) {
  eat(KW_FUNCTION);
  eat(TK_IDENT);

  checkFreshIdent(currentToken->string);
  Object* f = createFunctionObject(currentToken->string);
  declareObject(f);
  enterBlock(f->funcAttrs->scope);

  compileParams();
  eat(SB_COLON);
  f->funcAttrs->returnType = compileBasicType();

  eat(SB_SEMICOLON);
  compileBlock();
  eat(SB_SEMICOLON);

  exitBlock();
}

void compileProcDecl(void) {
  eat(KW_PROCEDURE);
  eat(TK_IDENT);

  checkFreshIdent(currentToken->string);
  Object* p = createProcedureObject(currentToken->string);
  declareObject(p);
  enterBlock(p->procAttrs->scope);

  compileParams();
  eat(SB_SEMICOLON);
  compileBlock();
  eat(SB_SEMICOLON);

  exitBlock();
}

/* =================================================
   TYPE
   ================================================= */

Type* compileType(void) {
  if (lookAhead->tokenType == KW_INTEGER) {
    eat(KW_INTEGER);
    return makeIntType();
  }
  if (lookAhead->tokenType == KW_CHAR) {
    eat(KW_CHAR);
    return makeCharType();
  }
  if (lookAhead->tokenType == KW_ARRAY) {
    eat(KW_ARRAY);
    eat(SB_LSEL);
    eat(TK_NUMBER);
    int size = currentToken->value;
    eat(SB_RSEL);
    eat(KW_OF);
    Type* elem = compileType();
    return makeArrayType(size, elem);
  }
  eat(TK_IDENT);
  Object* t = checkDeclaredType(currentToken->string);
  return duplicateType(t->typeAttrs->actualType);
}

/* =================================================
   PARAMETERS
   ================================================= */

void compileParam(void) {
  enum ParamKind kind = PARAM_VALUE;
  if (lookAhead->tokenType == KW_VAR) {
    eat(KW_VAR);
    kind = PARAM_REFERENCE;
  }
  eat(TK_IDENT);
  checkFreshIdent(currentToken->string);
  Object* p = createParameterObject(
      currentToken->string, kind,
      symtab->currentScope->owner);

  eat(SB_COLON);
  p->paramAttrs->type = compileBasicType();
  declareObject(p);
}

void compileParams(void) {
  if (lookAhead->tokenType == SB_LPAR) {
    eat(SB_LPAR);
    compileParam();
    while (lookAhead->tokenType == SB_SEMICOLON) {
      eat(SB_SEMICOLON);
      compileParam();
    }
    eat(SB_RPAR);
  }
}

/* =================================================
   STATEMENTS
   ================================================= */

Type* compileLValue(void) {
  eat(TK_IDENT);
  Object* obj = checkDeclaredLValueIdent(currentToken->string);

  Type* type = NULL;
  if (obj->kind == OBJ_VARIABLE)
    type = obj->varAttrs->type;
  else if (obj->kind == OBJ_PARAMETER)
    type = obj->paramAttrs->type;
  else if (obj->kind == OBJ_FUNCTION)
    type = obj->funcAttrs->returnType;
  else
    error(ERR_INVALID_LVALUE, currentToken->lineNo, currentToken->colNo);

  if (lookAhead->tokenType == SB_LSEL)
    type = compileIndexes(type);

  return type;
}

void compileAssignSt(void) {
  Type* lhs = compileLValue();
  eat(SB_ASSIGN);
  Type* rhs = compileExpression();
  checkTypeEquality(lhs, rhs);
}

void compileCallSt(void) {
  eat(KW_CALL);
  eat(TK_IDENT);
  Object* p = checkDeclaredProcedure(currentToken->string);
  compileArguments(p->procAttrs->paramList);
}

/* =================================================
   ARGUMENTS
   ================================================= */

void compileArgument(Object* param) {
  if (param->paramAttrs->kind == PARAM_REFERENCE) {
    Type* t = compileLValue();
    checkTypeEquality(t, param->paramAttrs->type);
  } else {
    Type* t = compileExpression();
    checkTypeEquality(t, param->paramAttrs->type);
  }
}

void compileArguments(ObjectNode* params) {
  eat(SB_LPAR);
  ObjectNode* p = params;
  if (p) {
    compileArgument(p->object);
    p = p->next;
    while (lookAhead->tokenType == SB_COMMA) {
      eat(SB_COMMA);
      if (!p) error(ERR_TOO_MANY_ARGUMENTS,
                    lookAhead->lineNo, lookAhead->colNo);
      compileArgument(p->object);
      p = p->next;
    }
  }
  if (p) error(ERR_TOO_FEW_ARGUMENTS,
               lookAhead->lineNo, lookAhead->colNo);
  eat(SB_RPAR);
}

/* =================================================
   EXPRESSIONS
   ================================================= */

Type* compileExpression(void) {
  Type* t = compileTerm();
  while (lookAhead->tokenType == SB_PLUS || lookAhead->tokenType == SB_MINUS) {
    eat(lookAhead->tokenType);
    Type* r = compileTerm();
    checkIntType(t);
    checkIntType(r);
  }
  return t;
}

Type* compileTerm(void) {
  Type* t = compileFactor();
  while (lookAhead->tokenType == SB_TIMES || lookAhead->tokenType == SB_SLASH) {
    eat(lookAhead->tokenType);
    Type* r = compileFactor();
    checkIntType(t);
    checkIntType(r);
  }
  return t;
}

Type* compileFactor(void) {
  if (lookAhead->tokenType == TK_NUMBER) {
    eat(TK_NUMBER);
    return makeIntType();
  }
  if (lookAhead->tokenType == TK_CHAR) {
    eat(TK_CHAR);
    return makeCharType();
  }
  if (lookAhead->tokenType == TK_IDENT) {
    eat(TK_IDENT);
    Object* o = checkDeclaredIdent(currentToken->string);
    if (o->kind == OBJ_FUNCTION) {
      compileArguments(o->funcAttrs->paramList);
      return o->funcAttrs->returnType;
    }
    if (o->kind == OBJ_VARIABLE) {
      Type* t = o->varAttrs->type;
      if (lookAhead->tokenType == SB_LSEL)
        t = compileIndexes(t);
      return t;
    }
    if (o->kind == OBJ_PARAMETER)
      return o->paramAttrs->type;
    if (o->kind == OBJ_CONSTANT)
      return o->constAttrs->value->type == TP_INT ?
             makeIntType() : makeCharType();
  }
  error(ERR_INVALID_FACTOR, lookAhead->lineNo, lookAhead->colNo);
  return NULL;
}

Type* compileIndexes(Type* arrayType) {
  while (lookAhead->tokenType == SB_LSEL) {
    if (arrayType->typeClass != TP_ARRAY)
      error(ERR_NOT_AN_ARRAY,
            lookAhead->lineNo, lookAhead->colNo);
    eat(SB_LSEL);
    Type* idx = compileExpression();
    checkIntType(idx);
    eat(SB_RSEL);
    arrayType = arrayType->arrayAttrs->elementType;
  }
  return arrayType;
}

/* ================================================= */

int compile(char *fileName) {
  if (openInputStream(fileName) == IO_ERROR)
    return IO_ERROR;

  currentToken = NULL;
  lookAhead = getValidToken();
  initSymTab();
  compileProgram();
  printObject(symtab->program, 0);
  cleanSymTab();

  free(currentToken);
  free(lookAhead);
  closeInputStream();
  return IO_SUCCESS;
}
